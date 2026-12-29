/-
A Yablo minor without a paradox. Mack Grenfell, December 2026.
Formalisation by Claude and OpenAI Codex. No human has reviewed the proof.

For any truth conditions whatever (`Val` below is an arbitrary function, with no hypothesis on it),
there is a strictly increasing `k` such that every reference graph that is isomorphic to the
stretched queue `Y_k` has an acceptable decoration.  If infinitely many sentences are independent of
the extension of the truth predicate, `Y_k` is itself a reference graph of some sentence.  So it
contains Yablo's graph as a finitary minor, and is not a reference graph of any r-paradoxical
sentence.

HOW TO READ THIS FILE.  Part 1 has the definitions that occur in the results.  They follow Beringer
and Schindler (2017), and condition (iii) of a finitary minor follows Zeng (2026).  Part 4, at the
end, states the results in terms of these definitions only.  Parts 2 and 3 are the proof.

WHAT LEAN DOES AND DOES NOT CERTIFY.  Lean's logic has the axiom of choice (`Classical.choice`), and
the proof below uses it freely.  So these are theorems of ordinary mathematics with Choice.  That the
argument can be carried out in ZF is a claim about the proof on paper, which Lean does not certify.
-/
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Logic.Relation
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Set Relation

namespace StretchedQueue

/-! ## Part 1. Definitions

### Sentences, dependence and reference graphs

Sentences are natural numbers.  A language enters only through its truth conditions, a function
`Val : Set ℕ → ℕ → Prop`: `Val X φ` says that the sentence `φ` is true when the truth predicate is
read as the set `X` of sentences. -/

/-- `φ` *depends on* the set `Φ` of sentences: for every `X`, the value of `φ` is the same when the
truth predicate is read as `X` and when it is read as `X ∩ Φ`. -/
def DependsOn (Val : Set ℕ → ℕ → Prop) (φ : ℕ) (Φ : Set ℕ) : Prop :=
  ∀ X : Set ℕ, Val X φ ↔ Val (X ∩ Φ) φ

/-- A directed graph whose vertices are sentences: a set of sentences, and a relation between its
members.  `arrow ψ χ` says that there is an arrow from `ψ` to `χ`. -/
structure SentenceGraph where
  /-- the sentences that are vertices of the graph -/
  verts : Set ℕ
  /-- the arrows -/
  arrow : verts → verts → Prop

/-- The set of the sentences to which the vertex `ψ` has an arrow. -/
def SentenceGraph.targets (H : SentenceGraph) (ψ : H.verts) : Set ℕ :=
  {χ | ∃ h : χ ∈ H.verts, H.arrow ψ ⟨χ, h⟩}

/-- `H` is a *reference graph* of the sentence `φ`: `φ` is a vertex, every vertex can be reached from
`φ` by following arrows (in zero or more steps), and every vertex depends on the set of the sentences
to which it has arrows. -/
def IsReferenceGraph (Val : Set ℕ → ℕ → Prop) (φ : ℕ) (H : SentenceGraph) : Prop :=
  (∃ h : φ ∈ H.verts, ∀ ψ : H.verts, ReflTransGen H.arrow ⟨φ, h⟩ ψ) ∧
  ∀ ψ : H.verts, DependsOn Val ψ (H.targets ψ)

/-- The assignment `d` of truth values to the vertices of `H` is an *acceptable decoration*: each
vertex `ψ` has the value `Val D ψ`, where `D` is the set of the sentences to which `ψ` has an arrow
and which have the value true. -/
def IsAcceptableDecoration (Val : Set ℕ → ℕ → Prop) (H : SentenceGraph) (d : H.verts → Bool) :
    Prop :=
  ∀ ψ : H.verts,
    d ψ = true ↔ Val {χ | ∃ h : χ ∈ H.verts, H.arrow ψ ⟨χ, h⟩ ∧ d ⟨χ, h⟩ = true} ψ

/-- `φ` is *r-paradoxical*: none of its reference graphs has an acceptable decoration. -/
def IsRParadoxical (Val : Set ℕ → ℕ → Prop) (φ : ℕ) : Prop :=
  ∀ H : SentenceGraph, IsReferenceGraph Val φ H → ¬ ∃ d, IsAcceptableDecoration Val H d

/-! ### Directed graphs

A directed graph is a type `V` of vertices with a relation `E : V → V → Prop`, where `E v w` says
that there is an arrow from `v` to `w`. -/

/-- The graphs `E` and `F` are *isomorphic*: some bijection `e` between the vertices satisfies
`F (e v) (e w) ↔ E v w` for all `v` and `w`. -/
def Isomorphic {V W : Type} (E : V → V → Prop) (F : W → W → Prop) : Prop :=
  ∃ e : V ≃ W, ∀ v w, F (e v) (e w) ↔ E v w

/-- The graph has no directed cycle: no vertex can be reached from itself in one or more steps. -/
def Acyclic {V : Type} (E : V → V → Prop) : Prop := ∀ v, ¬ TransGen E v v

/-- The arrows of `J` that begin and end in the block `C`.  A path of `J` inside `C` is a path of
these arrows. -/
def Inside {V : Type} (J : V → V → Prop) (C : Set V) (v w : V) : Prop := v ∈ C ∧ w ∈ C ∧ J v w

/-- The graph `E` contains Yablo's graph as a *finitary minor*: there are a subgraph, with vertex set
`W` and arrows `J`, and disjoint non-empty finite sets (blocks) `C 0`, `C 1`, … of its vertices, with
the properties (i) to (iii) below. -/
def HasFinitaryYabloMinor {V : Type} (E : V → V → Prop) : Prop :=
  ∃ (W : Set V) (J : V → V → Prop) (C : ℕ → Set V),
    -- `(W, J)` is a subgraph of `E`
    (∀ v w, J v w → v ∈ W ∧ w ∈ W ∧ E v w) ∧
    -- the blocks are non-empty finite sets of vertices of the subgraph, and are pairwise disjoint
    (∀ n, C n ⊆ W ∧ (C n).Nonempty ∧ (C n).Finite) ∧
    (∀ m n, m ≠ n → Disjoint (C m) (C n)) ∧
    -- (i) for `m ≠ n`, some arrow leads from `C m` to `C n` if and only if `m < n`
    (∀ m n, m ≠ n → ((∃ v ∈ C m, ∃ w ∈ C n, J v w) ↔ m < n)) ∧
    -- (ii) for `n > 0`, every vertex `v` of `C n` that receives an arrow from another block reaches,
    -- by a path inside `C n`, every vertex `w` of `C n` that sends an arrow to another block
    (∀ n, 0 < n → ∀ v ∈ C n, ∀ w ∈ C n,
      (∃ m, m ≠ n ∧ ∃ u ∈ C m, J u v) → (∃ m, m ≠ n ∧ ∃ u ∈ C m, J w u) →
        ReflTransGen (Inside J (C n)) v w) ∧
    -- (iii) each block is connected if directions are ignored, and every vertex `v` of `C 0` that
    -- receives no arrow from `C 0` reaches, inside `C 0`, every vertex `w` of `C 0` that sends an
    -- arrow to another block
    (∀ n, ∀ v ∈ C n, ∀ w ∈ C n,
      ReflTransGen (fun a b => Inside J (C n) a b ∨ Inside J (C n) b a) v w) ∧
    (∀ v ∈ C 0, ∀ w ∈ C 0,
      (¬ ∃ u ∈ C 0, J u v) → (∃ m, m ≠ 0 ∧ ∃ u ∈ C m, J w u) →
        ReflTransGen (Inside J (C 0)) v w)

/-! ### The stretched queue -/

/-- The vertices of the stretched queue `Y_k`: `q m` for every `m ≥ 0`, and `c m i` for `m ≥ 1` and
`1 ≤ i ≤ k m`.  (The number `k 0` plays no part.) -/
inductive QueueVertex (k : ℕ → ℕ) : Type
  | q (m : ℕ) : QueueVertex k
  | c (m i : ℕ) (h : 1 ≤ m ∧ 1 ≤ i ∧ i ≤ k m) : QueueVertex k

open QueueVertex

/-- The arrows of the stretched queue `Y_k`: from `q n` to `c m 1` whenever `n < m`, from `c m i` to
`c m (i + 1)`, from the last `c m (k m)` to `q m`, and no others. -/
def Queue (k : ℕ → ℕ) : QueueVertex k → QueueVertex k → Prop
  | q n, c m i _ => n < m ∧ i = 1
  | c m i _, c m' j _ => m' = m ∧ j = i + 1
  | c m i _, q n => n = m ∧ i = k m
  | q _, q _ => False

/-! ## Part 2. Lemmas about dependence and chains -/

section Safe

variable {V : Type}

/-- In an acyclic graph every non-empty finite set `S` has a member that receives no arrow from `S`. -/
theorem exists_source {E : V → V → Prop} (hac : Acyclic E) (S : Finset V) (hS : S.Nonempty) :
    ∃ v ∈ S, ∀ u ∈ S, ¬ E u v := by
  let r : S → S → Prop := fun a b => TransGen E a b
  have : IsTrans S r := ⟨fun _ _ _ h h' => TransGen.trans h h'⟩
  have : Std.Irrefl r := ⟨fun a h => hac a h⟩
  have wf : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
  obtain ⟨v, hv⟩ := hS
  obtain ⟨m, -, hm⟩ := wf.has_min univ ⟨⟨v, hv⟩, mem_univ _⟩
  exact ⟨m, m.2, fun u hu h => hm ⟨u, hu⟩ (mem_univ _) (TransGen.single h)⟩

/-- **The compactness step.**  A network on an acyclic graph has a fixed point if each vertex has only
finitely many out-neighbours. -/
theorem exists_fixedPoint (E : V → V → Prop) (hac : Acyclic E) (hfin : ∀ v, {w | E v w}.Finite)
    (f : V → (V → Bool) → Bool) (hf : ∀ v x y, (∀ w, E v w → x w = y w) → f v x = f v y) :
    ∃ x : V → Bool, ∀ v, x v = f v x := by
  classical
  -- finitely many conditions can be satisfied together
  have key : ∀ S : Finset V, ∃ x : V → Bool, ∀ v ∈ S, x v = f v x := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      rcases S.eq_empty_or_nonempty with rfl | hS
      · exact ⟨fun _ => false, by simp⟩
      obtain ⟨v, hv, hsrc⟩ := exists_source hac S hS
      obtain ⟨x, hx⟩ := ih (S.erase v) (Finset.erase_ssubset hv)
      have hupd : ∀ u ∈ S, f u (Function.update x v (f v x)) = f u x := by
        intro u hu
        refine hf u _ _ fun w hw => Function.update_of_ne ?_ _ _
        rintro rfl
        exact hsrc u hu hw
      refine ⟨Function.update x v (f v x), fun u hu => ?_⟩
      rw [hupd u hu]
      by_cases huv : u = v
      · subst huv; simp
      · rw [Function.update_of_ne huv]
        exact hx u (Finset.mem_erase.2 ⟨huv, hu⟩)
  -- each condition is closed
  have hcont : ∀ v, Continuous (f v) := by
    intro v
    rw [continuous_discrete_rng]
    intro b
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hop : IsOpen (Set.pi {w | E v w} fun w => ({x w} : Set Bool)) :=
      isOpen_set_pi (hfin v) fun _ _ => isOpen_discrete _
    refine Filter.mem_of_superset (hop.mem_nhds fun w _ => rfl) fun y hy => ?_
    have : f v y = f v x := hf v y x fun w hw => hy w hw
    simpa [this] using hx
  obtain ⟨x, hx⟩ := CompactSpace.iInter_nonempty (t := fun v => {x : V → Bool | x v = f v x})
    (fun v => isClosed_eq (continuous_apply v) (hcont v))
    (fun S => by
      obtain ⟨x, hx⟩ := key S
      exact ⟨x, by simpa using hx⟩)
  exact ⟨x, by simpa using hx⟩

end Safe

section Chains

variable {Val : Set ℕ → ℕ → Prop}

theorem DependsOn.mono {φ : ℕ} {Φ Ψ : Set ℕ} (h : DependsOn Val φ Φ) (hs : Φ ⊆ Ψ) :
    DependsOn Val φ Ψ := by
  intro X
  rw [h X, h (X ∩ Ψ), inter_assoc, inter_eq_self_of_subset_right hs]

theorem DependsOn.inter {φ : ℕ} {Φ Ψ : Set ℕ} (h : DependsOn Val φ Φ) (h' : DependsOn Val φ Ψ) :
    DependsOn Val φ (Φ ∩ Ψ) := by
  intro X
  rw [h X, h' (X ∩ Φ), inter_assoc]

/-- Sets that agree on `Φ` give the same value to a sentence that depends on `Φ`. -/
theorem DependsOn.congr {φ : ℕ} {Φ X Y : Set ℕ} (h : DependsOn Val φ Φ)
    (hXY : ∀ χ ∈ Φ, χ ∈ X ↔ χ ∈ Y) : Val X φ ↔ Val Y φ := by
  have : X ∩ Φ = Y ∩ Φ := by
    ext χ
    exact ⟨fun hx => ⟨(hXY χ hx.2).1 hx.1, hx.2⟩, fun hx => ⟨(hXY χ hx.2).2 hx.1, hx.2⟩⟩
  rw [h X, h Y, this]

variable (Val) in
/-- `φ` is *constant*: it depends on the empty set. -/
def Constant (φ : ℕ) : Prop := DependsOn Val φ ∅

variable (Val) in
/-- `ψ` is `φ⁺`: `φ` is not constant and depends on `{ψ}`. -/
def Next (φ ψ : ℕ) : Prop := ¬ Constant Val φ ∧ DependsOn Val φ {ψ}

variable (Val) in
/-- `φ` is *proper*: it is not constant and `φ⁺` is not defined. -/
def Proper (φ : ℕ) : Prop := ¬ Constant Val φ ∧ ∀ ψ, ¬ DependsOn Val φ {ψ}

variable (Val) in
/-- `ChainLength φ n`: the chain `φ, φ⁺, φ⁺⁺, …` arrives at a proper sentence after `n` steps. -/
inductive ChainLength : ℕ → ℕ → Prop
  | proper {φ : ℕ} (h : Proper Val φ) : ChainLength φ 0
  | next {φ ψ n : ℕ} (h : Next Val φ ψ) (h' : ChainLength ψ n) : ChainLength φ (n + 1)

variable (Val) in
/-- `φ` is *open*: its chain ends at a proper sentence. -/
def Open (φ : ℕ) : Prop := ∃ n, ChainLength Val φ n

variable (Val) in
/-- `φ` is *closed*: its chain neither ends at a proper sentence nor runs into a cycle.  So it ends at
a constant sentence, or is infinite without repetitions. -/
def Closed (φ : ℕ) : Prop :=
  ¬ Open Val φ ∧ ∀ ψ, ReflTransGen (Next Val) φ ψ → ¬ TransGen (Next Val) ψ ψ

theorem Next.unique {φ ψ χ : ℕ} (h : Next Val φ ψ) (h' : Next Val φ χ) : ψ = χ := by
  by_contra hne
  refine h.1 ?_
  have := h.2.inter h'.2
  rwa [singleton_inter_eq_empty.2 (by simpa using hne)] at this

theorem ChainLength.unique {φ m n : ℕ} (h : ChainLength Val φ m) (h' : ChainLength Val φ n) :
    m = n := by
  induction h generalizing n with
  | proper h =>
    cases h' with
    | proper _ => rfl
    | next h1 _ => exact absurd h1.2 (h.2 _)
  | next h1 _ ih =>
    cases h' with
    | proper h => exact absurd h1.2 (h.2 _)
    | next h2 h3 =>
      cases h1.unique h2
      rw [ih h3]

theorem Next.open_iff {φ ψ : ℕ} (h : Next Val φ ψ) : Open Val φ ↔ Open Val ψ := by
  constructor
  · rintro ⟨n, hn⟩
    cases hn with
    | proper hp => exact absurd h.2 (hp.2 _)
    | next h1 h2 =>
      cases h.unique h1
      exact ⟨_, h2⟩
  · rintro ⟨n, hn⟩
    exact ⟨_, .next h hn⟩

theorem Closed.next {φ ψ : ℕ} (h : Closed Val φ) (hn : Next Val φ ψ) : Closed Val ψ :=
  ⟨fun ho => h.1 (hn.open_iff.2 ho), fun χ hχ => h.2 χ (.head hn hχ)⟩

/-- Every sentence is constant, or proper, or has a next one. -/
theorem trichotomy (φ : ℕ) : Constant Val φ ∨ Proper Val φ ∨ ∃ ψ, Next Val φ ψ := by
  by_cases h : Constant Val φ
  · exact .inl h
  by_cases h' : ∃ ψ, DependsOn Val φ {ψ}
  · obtain ⟨ψ, hψ⟩ := h'
    exact .inr (.inr ⟨ψ, h, hψ⟩)
  · exact .inr (.inl ⟨h, not_exists.1 h'⟩)

variable (Val) in
/-- `g` gives correct values to the closed sentences. -/
def IsClosedValuation (g : ℕ → Bool) : Prop :=
  ∀ φ, Closed Val φ → (Constant Val φ → (g φ = true ↔ Val ∅ φ)) ∧
    ∀ ψ, Next Val φ ψ → (g φ = true ↔ Val {χ | χ = ψ ∧ g χ = true} φ)

variable (Val) in
/-- **The function `g`.** -/
theorem exists_closedValuation : ∃ g, IsClosedValuation Val g := by
  classical
  let E : ℕ → ℕ → Prop := fun φ ψ => Closed Val φ ∧ Next Val φ ψ
  have hac : Acyclic E := by
    intro φ h
    have hc : Closed Val φ := by
      obtain ⟨_, h1, _⟩ := TransGen.head'_iff.1 h
      exact h1.1
    exact hc.2 φ .refl (TransGen.mono (fun _ _ h => h.2) _ _ h)
  have hfin : ∀ φ, {ψ | E φ ψ}.Finite := fun φ =>
    Set.Subsingleton.finite fun a ha b hb => ha.2.unique hb.2
  obtain ⟨g, hg⟩ := exists_fixedPoint E hac hfin
    (fun φ x => decide (Val {χ | E φ χ ∧ x χ = true} φ)) (by
      intro φ x y hxy
      have : {χ | E φ χ ∧ x χ = true} = {χ | E φ χ ∧ y χ = true} := by
        ext χ
        exact and_congr_right fun h => by rw [hxy χ h]
      simp only [this])
  refine ⟨g, fun φ hφ => ⟨fun hc => ?_, fun ψ hψ => ?_⟩⟩
  · rw [hg φ, decide_eq_true_iff]
    exact hc.congr (by simp)
  · rw [hg φ, decide_eq_true_iff]
    refine hψ.2.congr ?_
    rintro χ rfl
    simp [E, hφ, hψ]

variable (Val) in
/-- `X'`: the set `X` with the values of the closed sentences replaced by those given by `g`. -/
def Fill (g : ℕ → Bool) (X : Set ℕ) : Set ℕ :=
  {χ | (Open Val χ ∧ χ ∈ X) ∨ (¬ Open Val χ ∧ g χ = true)}

/-! ### Reference graphs without cycles -/

variable {H : SentenceGraph}

/-- The chain of a vertex follows arrows. -/
theorem Next.arrow (hdep : ∀ ψ : H.verts, DependsOn Val ψ (H.targets ψ)) {φ : H.verts} {ψ : ℕ}
    (h : Next Val φ ψ) : ∃ hψ : ψ ∈ H.verts, H.arrow φ ⟨ψ, hψ⟩ := by
  by_contra hno
  refine h.1 ?_
  have := h.2.inter (hdep φ)
  have hno' : ψ ∉ H.targets φ := hno
  rwa [singleton_inter_eq_empty.2 hno'] at this

/-- As there are no cycles, a vertex that is not open is closed. -/
theorem closed_of_not_open (hdep : ∀ ψ : H.verts, DependsOn Val ψ (H.targets ψ))
    (hac : Acyclic H.arrow) (φ : H.verts) (h : ¬ Open Val φ) : Closed Val φ := by
  have lift : ∀ (φ : H.verts) (ψ : ℕ), TransGen (Next Val) φ ψ →
      ∃ hψ : ψ ∈ H.verts, TransGen H.arrow φ ⟨ψ, hψ⟩ := by
    intro φ ψ hψ
    induction hψ with
    | single h1 =>
      obtain ⟨h2, h3⟩ := h1.arrow hdep
      exact ⟨h2, .single h3⟩
    | tail _ h1 ih =>
      obtain ⟨h2, h3⟩ := ih
      obtain ⟨h4, h5⟩ := Next.arrow (φ := ⟨_, h2⟩) hdep h1
      exact ⟨h4, h3.tail h5⟩
  refine ⟨h, fun ψ hψ hcyc => ?_⟩
  have hmem : ψ ∈ H.verts := by
    rcases reflTransGen_iff_eq_or_transGen.1 hψ with rfl | h1
    · exact φ.2
    · exact (lift φ ψ h1).1
  exact hac ⟨ψ, hmem⟩ (lift ⟨ψ, hmem⟩ ψ hcyc).2

/-- If `φ` depends on `Φ`, the value of `φ` for `X'` depends only on which open members of `Φ` are in
`X`. -/
theorem fill_congr {φ : ℕ} {Φ X Y : Set ℕ} (g : ℕ → Bool) (h : DependsOn Val φ Φ)
    (hXY : ∀ χ ∈ Φ, Open Val χ → (χ ∈ X ↔ χ ∈ Y)) :
    Val (Fill Val g X) φ ↔ Val (Fill Val g Y) φ := by
  refine h.congr fun χ hχ => ?_
  by_cases ho : Open Val χ
  · simp [Fill, ho, hXY χ hχ ho]
  · simp [Fill, ho]

variable (Val) in
/-- The value of `φ` as a function of `X` (the paper's `F_φ`) depends on finitely many of the open
sentences to which `φ` has arrows. -/
def HasFiniteSupport (g : ℕ → Bool) (H : SentenceGraph) (φ : H.verts) : Prop :=
  ∃ A : Set ℕ, A.Finite ∧ A ⊆ {χ | χ ∈ H.targets φ ∧ Open Val χ} ∧
    ∀ X, Val (Fill Val g X) φ ↔ Val (Fill Val g (X ∩ A)) φ

/-- If every proper vertex has finite support, there is an acceptable decoration.  This is the
compactness argument together with the final check at each kind of vertex. -/
theorem exists_decoration {g : ℕ → Bool} (hg : IsClosedValuation Val g)
    (hdep : ∀ ψ : H.verts, DependsOn Val ψ (H.targets ψ)) (hac : Acyclic H.arrow)
    (hsup : ∀ φ : H.verts, Proper Val φ → HasFiniteSupport Val g H φ) :
    ∃ d, IsAcceptableDecoration Val H d := by
  classical
  choose! A hAfin hAsub hA using hsup
  -- the arrows that matter
  let E : H.verts → H.verts → Prop := fun a b =>
    H.arrow a b ∧ (Next Val a b ∨ (Proper Val a ∧ (b : ℕ) ∈ A a))
  have hEac : Acyclic E := fun v h => hac v (TransGen.mono (fun _ _ h => h.1) _ _ h)
  have hEfin : ∀ v, {w | E v w}.Finite := by
    intro v
    by_cases hv : Proper Val v
    · refine ((hAfin v hv).preimage (f := ((↑) : H.verts → ℕ))
        Subtype.val_injective.injOn).subset ?_
      rintro w ⟨-, h | h⟩
      · exact absurd h.2 (hv.2 _)
      · exact h.2
    · refine Set.Subsingleton.finite ?_
      rintro a ⟨-, ha | ha⟩ b ⟨-, hb | hb⟩
      · exact Subtype.ext (ha.unique hb)
      · exact absurd hb.1 hv
      · exact absurd ha.1 hv
      · exact absurd ha.1 hv
  let D : H.verts → (H.verts → Bool) → Set ℕ := fun v x =>
    {χ | ∃ h : χ ∈ H.verts, E v ⟨χ, h⟩ ∧ x ⟨χ, h⟩ = true}
  let f : H.verts → (H.verts → Bool) → Bool := fun v x =>
    if Open Val v then
      if Proper Val v then decide (Val (Fill Val g (D v x)) v) else decide (Val (D v x) v)
    else g v
  obtain ⟨x, hx⟩ := exists_fixedPoint E hEac hEfin f (by
    intro v x y hxy
    have : D v x = D v y := by
      ext χ
      exact exists_congr fun h => and_congr_right fun h' => by rw [hxy _ h']
    simp only [f, this])
  have hclosed : ∀ v : H.verts, ¬ Open Val v → x v = g v := by
    intro v hv
    rw [hx v]
    simp only [f, if_neg hv]
  refine ⟨x, fun v => ?_⟩
  rcases trichotomy (Val := Val) (v : ℕ) with hc | hp | ⟨ψ, hn⟩
  · -- constant sentences
    have hno : ¬ Open Val v := by
      rintro ⟨n, hn⟩
      cases hn with
      | proper h => exact h.1 hc
      | next h _ => exact h.1 hc
    rw [hclosed v hno, (hg v (closed_of_not_open hdep hac v hno)).1 hc]
    exact hc.congr (by simp)
  · -- proper sentences
    have ho : Open Val v := ⟨0, .proper hp⟩
    rw [hx v]
    simp only [f, if_pos ho, if_pos hp, decide_eq_true_iff]
    let X : Set ℕ := {χ | ∃ h : χ ∈ H.verts, x ⟨χ, h⟩ = true}
    have hXA : Val (Fill Val g (D v x)) v ↔ Val (Fill Val g X) v := by
      have : D v x = X ∩ A v := by
        ext χ
        constructor
        · rintro ⟨h1, ⟨-, h2 | h2⟩, h3⟩
          · exact absurd h2.2 (hp.2 _)
          · exact ⟨⟨h1, h3⟩, h2.2⟩
        · rintro ⟨⟨h1, h3⟩, h2⟩
          obtain ⟨h4, h5⟩ := (hAsub v hp h2).1
          exact ⟨h1, ⟨h5, .inr ⟨hp, h2⟩⟩, h3⟩
      rw [this, ← hA v hp X]
    rw [hXA]
    refine (hdep v).congr ?_
    rintro χ ⟨h1, h2⟩
    by_cases hχ : Open Val χ
    · simp [Fill, X, hχ, h1, h2]
    · have := hclosed ⟨χ, h1⟩ hχ
      simp only at this
      simp [Fill, hχ, h1, h2, this]
  · -- sentences whose value is determined by the next one
    obtain ⟨hψ, harr⟩ := hn.arrow hdep
    by_cases ho : Open Val v
    · have hp : ¬ Proper Val v := fun hp => hp.2 _ hn.2
      rw [hx v]
      simp only [f, if_pos ho, if_neg hp, decide_eq_true_iff]
      refine hn.2.congr ?_
      rintro χ rfl
      simp [D, E, hψ, harr, hn]
    · have hcl := closed_of_not_open hdep hac v ho
      rw [hclosed v ho, (hg v hcl).2 ψ hn]
      refine hn.2.congr ?_
      rintro χ rfl
      have := hclosed ⟨χ, hψ⟩ (hcl.next hn).1
      simp [hψ, harr, this]

end Chains

/-! ## Part 3. Stretched queues -/

section Queues

variable {k : ℕ → ℕ}

/-- The number of the block to which a vertex belongs. -/
def block : QueueVertex k → ℕ
  | q m => m
  | c m _ _ => m

/-- The place of a vertex in its block. -/
def place : QueueVertex k → ℕ
  | q m => k m + 1
  | c _ i _ => i

/-- Arrows lead to a later block, or to a later place in the same block. -/
theorem queue_increases {v w : QueueVertex k} (h : Queue k v w) :
    block v < block w ∨ (block v = block w ∧ place v < place w) := by
  rcases v with n | ⟨m, i, hi⟩ <;> rcases w with n' | ⟨m', i', hi'⟩ <;>
    simp only [Queue, block, place] at h ⊢
  · exact .inl h.1
  · obtain ⟨rfl, rfl⟩ := h; right; omega
  · right; omega

theorem queue_acyclic (k : ℕ → ℕ) : Acyclic (Queue k) := by
  have key : ∀ v w : QueueVertex k, TransGen (Queue k) v w →
      block v < block w ∨ (block v = block w ∧ place v < place w) := by
    intro v w h
    induction h with
    | single h => exact queue_increases h
    | tail _ h ih => have := queue_increases h; omega
  intro v h
  have := key v v h
  omega

/-- A path inside a block, from a place in front of `q m` to a later place. -/
theorem path_c (m i j : ℕ) (hi : 1 ≤ m ∧ 1 ≤ i ∧ i ≤ k m) (hj : 1 ≤ m ∧ 1 ≤ j ∧ j ≤ k m)
    (hij : i ≤ j) :
    ReflTransGen (Inside (Queue k) {v | block v = m}) (c m i hi) (c m j hj) := by
  induction j, hij using Nat.le_induction with
  | base => exact .refl
  | succ j hij ih =>
    exact (ih ⟨hi.1, by omega, by omega⟩).tail ⟨rfl, rfl, rfl, rfl⟩

theorem path_q (m i : ℕ) (hi : 1 ≤ m ∧ 1 ≤ i ∧ i ≤ k m) :
    ReflTransGen (Inside (Queue k) {v | block v = m}) (c m i hi) (q m) :=
  (path_c m i (k m) hi ⟨hi.1, by omega, le_rfl⟩ hi.2.2).tail ⟨rfl, rfl, rfl, rfl⟩

/-- In a block every vertex reaches the vertex `q m`. -/
theorem path_to_q (v : QueueVertex k) :
    ReflTransGen (Inside (Queue k) {w | block w = block v}) v (q (block v)) := by
  rcases v with m | ⟨m, i, hi⟩
  · exact .refl
  · exact path_q m i hi

theorem inside_reflTransGen {V : Type} {J : V → V → Prop} {C : Set V} {v w : V}
    (h : ReflTransGen (Inside J C) v w) : ReflTransGen J v w :=
  ReflTransGen.mono (fun _ _ h => h.2.2) _ _ h

/-- Every vertex of a stretched queue can be reached from `q 0`. -/
theorem queue_reachable (hk : ∀ m, 1 ≤ m → 1 ≤ k m) (v : QueueVertex k) :
    ReflTransGen (Queue k) (q 0) v := by
  have first : ∀ m (hm : 1 ≤ m), ReflTransGen (Queue k) (q 0) (c m 1 ⟨hm, le_rfl, hk m hm⟩) :=
    fun m hm => .single ⟨hm, rfl⟩
  rcases v with m | ⟨m, i, hi⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact .refl
    · exact (first m hm).trans (inside_reflTransGen (path_q m 1 _))
  · exact (first m hi.1).trans (inside_reflTransGen (path_c m 1 i _ hi hi.2.1))

/-- A stretched queue contains Yablo's graph as a finitary minor. -/
theorem queue_minor (hk : ∀ m, 1 ≤ m → 1 ≤ k m) : HasFinitaryYabloMinor (Queue k) := by
  refine ⟨univ, Queue k, fun n => {v | block v = n}, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun v w h => ⟨mem_univ _, mem_univ _, h⟩
  · refine fun n => ⟨subset_univ _, ⟨q n, rfl⟩, ?_⟩
    have hinj : InjOn place {v : QueueVertex k | block v = n} := by
      rintro (m | ⟨m, i, hi⟩) hv (m' | ⟨m', i', hi'⟩) hw h <;>
        simp only [block, place, mem_ofPred_eq] at hv hw h <;> subst hv <;> subst hw
      · rfl
      · omega
      · omega
      · subst h; rfl
    refine Set.Finite.of_finite_image ((finite_Iic (k n + 1)).subset ?_) hinj
    rintro _ ⟨m | ⟨m, i, hi⟩, hv, rfl⟩ <;> simp only [block, mem_ofPred_eq] at hv <;> subst hv <;>
      simp only [place, mem_Iic]
    · exact le_rfl
    · omega
  · intro m n hmn
    rw [Set.disjoint_left]
    exact fun v hv hw => hmn (hv.symm.trans hw)
  · intro m n hmn
    constructor
    · rintro ⟨v, rfl, w, rfl, h⟩
      have := queue_increases h
      omega
    · intro h
      exact ⟨q m, rfl, c n 1 ⟨by omega, le_rfl, hk n (by omega)⟩, rfl, h, rfl⟩
  · intro n _ v hv w hw _ ⟨m, hm, u, hu, h⟩
    -- the only vertex of a block that sends an arrow to another block is `q n`
    have hw' : w = q n := by
      rcases w with m' | ⟨m', i, hi⟩
      · exact congrArg q hw
      · exfalso
        rcases u with n' | ⟨n', i', hi'⟩ <;> simp only [Queue, block, mem_ofPred_eq] at h hu hw <;>
          omega
    have hv' : block v = n := hv
    subst hv'
    rw [hw']
    exact path_to_q v
  · intro n v hv w hw
    have sym : ∀ {a b : QueueVertex k}, ReflTransGen (Inside (Queue k) {v | block v = n}) a b →
        ReflTransGen (fun a b => Inside (Queue k) {v | block v = n} a b ∨
          Inside (Queue k) {v | block v = n} b a) b a := by
      intro a b h
      induction h with
      | refl => exact .refl
      | tail _ h ih => exact .head (.inr h) ih
    have hv' : block v = n := hv
    have hw' : block w = n := hw
    have h1 := path_to_q v
    have h2 := path_to_q w
    rw [hv'] at h1
    rw [hw'] at h2
    exact (ReflTransGen.mono (fun _ _ h => .inl h) _ _ h1).trans (sym h2)
  · -- the block `C 0` has the single vertex `q 0`
    have zero : ∀ v : QueueVertex k, block v = 0 → v = q 0 := by
      rintro (m | ⟨m, i, hi⟩) h <;> simp only [block] at h
      · rw [h]
      · omega
    intro v hv w hw _ _
    rw [zero v hv, zero w hw]

end Queues

section Lengths

variable {Val : Set ℕ → ℕ → Prop} {k : ℕ → ℕ} {H : SentenceGraph}

/-- The chain of `c m i` runs through the rest of the block to `q m`. -/
theorem chain_through_block (hdep : ∀ ψ : H.verts, DependsOn Val ψ (H.targets ψ))
    (e : QueueVertex k ≃ H.verts) (he : ∀ v w, H.arrow (e v) (e w) ↔ Queue k v w) (m : ℕ) :
    ∀ (j i L : ℕ) (hi : 1 ≤ m ∧ 1 ≤ i ∧ i ≤ k m), i + j = k m →
      ChainLength Val (e (c m i hi)) L →
        ∃ L', L = L' + (j + 1) ∧ ChainLength Val (e (q m)) L' := by
  -- a vertex `c m i` has a single arrow, so it is not proper, and its chain goes on along the arrow
  have step : ∀ (i L : ℕ) (hi : 1 ≤ m ∧ 1 ≤ i ∧ i ≤ k m) (w : QueueVertex k),
      (∀ u, Queue k (c m i hi) u → u = w) → ChainLength Val (e (c m i hi)) L →
        ∃ L', L = L' + 1 ∧ ChainLength Val (e w) L' := by
    intro i L hi w hw h
    cases h with
    | proper hp =>
      refine absurd ((hdep (e (c m i hi))).mono ?_) (hp.2 (e w))
      rintro χ ⟨h1, h2⟩
      obtain ⟨u, hu⟩ := e.surjective ⟨χ, h1⟩
      rw [← hu, he] at h2
      rw [mem_singleton_iff, ← hw u h2, hu]
    | next h1 h2 =>
      obtain ⟨h3, h4⟩ := h1.arrow hdep
      obtain ⟨u, hu⟩ := e.surjective ⟨_, h3⟩
      rw [← hu, he] at h4
      refine ⟨_, rfl, ?_⟩
      rw [← hw u h4, hu]
      exact h2
  intro j
  induction j with
  | zero =>
    intro i L hi hij h
    refine step i L hi (q m) ?_ h
    rintro (n | ⟨m', i', hi'⟩) hu <;> simp only [Queue] at hu
    · rw [hu.1]
    · obtain ⟨rfl, rfl⟩ := hu; omega
  | succ j ih =>
    intro i L hi hij h
    obtain ⟨L', rfl, h'⟩ := step i L hi (c m (i + 1) ⟨hi.1, by omega, by omega⟩) (by
      rintro (n | ⟨m', i', hi'⟩) hu <;> simp only [Queue] at hu
      · omega
      · obtain ⟨rfl, rfl⟩ := hu; rfl) h
    obtain ⟨L'', rfl, h''⟩ := ih (i + 1) L' _ (by omega) h'
    exact ⟨L'', by omega, h''⟩

/-- **Lengths.**  Let `k m + 1 = 2 ^ α m`, with `α` strictly increasing.  If `c m 1` is open and its
chain has `L` steps, then `L + 1` is a sum of different powers of two, one for each block through
which the chain runs, and `2 ^ α m` is the smallest.  So `L + 1` is `2 ^ α m` times an odd number. -/
theorem chain_length {α : ℕ → ℕ} (hα : StrictMono α) (hk : ∀ m, k m + 1 = 2 ^ α m)
    (hdep : ∀ ψ : H.verts, DependsOn Val ψ (H.targets ψ))
    (e : QueueVertex k ≃ H.verts) (he : ∀ v w, H.arrow (e v) (e w) ↔ Queue k v w) :
    ∀ (L m : ℕ) (hm : 1 ≤ m ∧ 1 ≤ 1 ∧ 1 ≤ k m), ChainLength Val (e (c m 1 hm)) L →
      ∃ j, L + 1 = 2 ^ α m * (2 * j + 1) := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro m hm h
    obtain ⟨L', hL, h'⟩ :=
      chain_through_block hdep e he m (k m - 1) 1 L hm (by have := hm.2.2; omega) h
    have hkm := hk m
    have hm1 := hm.2.2
    cases h' with
    | proper _ => exact ⟨0, by omega⟩
    | next h1 h2 =>
      rename_i ψ n
      obtain ⟨h3, h4⟩ := h1.arrow hdep
      obtain ⟨u, hu⟩ := e.surjective ⟨ψ, h3⟩
      rw [← hu, he] at h4
      rcases u with n' | ⟨m', i', hi'⟩ <;> simp only [Queue] at h4
      obtain ⟨hlt, rfl⟩ := h4
      have h5 : ChainLength Val (e (c m' 1 hi')) n := by rw [hu]; exact h2
      obtain ⟨j, hj⟩ := ih n (by omega) m' hi' h5
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (hα hlt)
      refine ⟨2 ^ d * (2 * j + 1), ?_⟩
      have h6 : L + 1 = 2 ^ α m + (n + 1) := by omega
      rw [h6, hj, hd]
      ring

/-- The lowest binary digit of a positive number is determined by the number. -/
theorem lowest_digit {a b i j : ℕ} (h : 2 ^ a * (2 * i + 1) = 2 ^ b * (2 * j + 1)) : a = b := by
  have key : ∀ {a b i j : ℕ}, 2 ^ a * (2 * i + 1) = 2 ^ b * (2 * j + 1) → ¬ a < b := by
    intro a b i j h hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
    have h1 : 2 ^ a * (2 * i + 1) = 2 ^ a * (2 * (2 ^ d * (2 * j + 1))) := by rw [h]; ring
    have := Nat.eq_of_mul_eq_mul_left (by positivity) h1
    omega
  have h1 := key h
  have h2 := key h.symm
  omega

end Lengths

section Coding

open Classical in
/-- `code z m` is the number written `1t` in binary, where `t` is the sequence of the first `m`
values of the characteristic function of `z`. -/
noncomputable def code (z : Set ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => 2 * code z m + if m ∈ z then 1 else 0

theorem code_bounds (z : Set ℕ) (m : ℕ) : 2 ^ m ≤ code z m ∧ code z m < 2 ^ (m + 1) := by
  induction m with
  | zero => simp [code]
  | succ m ih =>
    have h1 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have h2 : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by ring
    simp only [code]
    split_ifs <;> omega

theorem code_strictMono (z : Set ℕ) : StrictMono (code z) := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  have h1 := (code_bounds z m).1
  have h2 : 0 < 2 ^ m := by positivity
  simp only [code]
  split_ifs <;> omega

/-- Equal codes come from equal finite sequences. -/
theorem code_inj {z w : Set ℕ} {m n : ℕ} (h : code z m = code w n) :
    m = n ∧ ∀ i < m, (i ∈ z ↔ i ∈ w) := by
  have hmn : m = n := by
    have h1 := code_bounds z m
    have h2 := code_bounds w n
    have h3 : m < n + 1 := (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).1 (by omega)
    have h4 : n < m + 1 := (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).1 (by omega)
    omega
  subst hmn
  refine ⟨rfl, ?_⟩
  induction m with
  | zero => intro i hi; omega
  | succ m ih =>
    simp only [code] at h
    have h1 : code z m = code w m := by split_ifs at h <;> omega
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact ih h1 i hi
    · split_ifs at h with h2 h3 h3
      · simp [h2, h3]
      · omega
      · omega
      · simp [h2, h3]

/-- The lengths `k_z(m) = 2 ^ code z m - 1`. -/
noncomputable def lengths (z : Set ℕ) (m : ℕ) : ℕ := 2 ^ code z m - 1

theorem lengths_add_one (z : Set ℕ) (m : ℕ) : lengths z m + 1 = 2 ^ code z m := by
  have : 0 < 2 ^ code z m := by positivity
  simp only [lengths]
  omega

theorem lengths_strictMono (z : Set ℕ) : StrictMono (lengths z) := by
  intro m n h
  have := Nat.pow_lt_pow_right (a := 2) (by norm_num) (code_strictMono z h)
  have h1 := lengths_add_one z m
  have h2 := lengths_add_one z n
  omega

end Coding

/-- `φ` witnesses that `z` is bad: `φ` is a proper vertex without finite support in some graph of
sentences that is isomorphic to `Y_k` for `k = lengths z`, and in which every sentence depends on the
set of the sentences to which it has arrows. -/
def Witness (Val : Set ℕ → ℕ → Prop) (g : ℕ → Bool) (z : Set ℕ) (φ : ℕ) : Prop :=
  ∃ H : SentenceGraph, (∀ ψ : H.verts, DependsOn Val ψ (H.targets ψ)) ∧
    Isomorphic (Queue (lengths z)) H.arrow ∧
    ∃ h : φ ∈ H.verts, Proper Val φ ∧ ¬ HasFiniteSupport Val g H ⟨φ, h⟩

/-- **Different bad `z` have different witnesses.** -/
theorem witness_unique {Val : Set ℕ → ℕ → Prop} {g : ℕ → Bool} {z w : Set ℕ} {φ : ℕ}
    (hz : Witness Val g z φ) (hw : Witness Val g w φ) : z = w := by
  by_contra hne
  obtain ⟨N, hN⟩ : ∃ N, ¬ (N ∈ z ↔ N ∈ w) := by
    by_contra hno
    exact hne (Set.ext fun i => not_not.1 (not_exists.1 hno i))
  obtain ⟨H, hdep, ⟨e, he⟩, hφ, hp, hno⟩ := hz
  obtain ⟨H', hdep', ⟨e', he'⟩, hφ', -, -⟩ := hw
  -- an out-neighbour of a proper vertex is a first sentence `c m 1`
  have first : ∀ (y : Set ℕ) (K : SentenceGraph) (_ : ∀ ψ : K.verts, DependsOn Val ψ (K.targets ψ))
      (d : QueueVertex (lengths y) ≃ K.verts)
      (_ : ∀ v w, K.arrow (d v) (d w) ↔ Queue (lengths y) v w) (h : φ ∈ K.verts),
      ∀ s ∈ K.targets ⟨φ, h⟩, ∃ m hm, s = d (c m 1 hm) := by
    rintro y K hK d hd h s ⟨hs, harr⟩
    obtain ⟨v, hv⟩ := d.surjective ⟨φ, h⟩
    obtain ⟨u, hu⟩ := d.surjective ⟨s, hs⟩
    rw [← hv, ← hu, hd] at harr
    have hs' : s = d u := by rw [hu]
    rcases v with n | ⟨m, i, hi⟩
    · rcases u with n' | ⟨m', i', hi'⟩ <;> simp only [Queue] at harr
      obtain ⟨-, rfl⟩ := harr
      exact ⟨m', hi', hs'⟩
    · -- a vertex `c m i` has a single arrow and is not proper
      exfalso
      refine hp.2 (d u) ((hK ⟨φ, h⟩).mono ?_)
      rintro χ ⟨h1, h2⟩
      obtain ⟨u', hu'⟩ := d.surjective ⟨χ, h1⟩
      rw [← hv, ← hu', hd] at h2
      have : u' = u := by
        rcases u with n | ⟨m1, i1, h1⟩ <;> rcases u' with n' | ⟨m2, i2, h2⟩ <;>
          simp only [Queue] at harr h2
        · rw [harr.1, h2.1]
        · obtain ⟨rfl, rfl⟩ := h2; omega
        · obtain ⟨rfl, rfl⟩ := harr; omega
        · obtain ⟨rfl, rfl⟩ := harr
          obtain ⟨rfl, rfl⟩ := h2
          rfl
      rw [mem_singleton_iff, ← this, hu']
  let A : Set ℕ := {χ | (χ ∈ H.targets ⟨φ, hφ⟩ ∧ Open Val χ) ∧ χ ∈ H'.targets ⟨φ, hφ'⟩}
  refine hno ⟨A, ?_, fun χ h => h.1, fun X => ?_⟩
  · -- `A` is finite: `c m 1` can be in `A` only for `m ≤ N`
    let t : ℕ → ℕ := fun m => if hm : 1 ≤ m ∧ 1 ≤ 1 ∧ 1 ≤ lengths z m then e (c m 1 hm) else 0
    refine ((finite_Iic N).image t).subset ?_
    rintro s ⟨⟨hs, L, hL⟩, hs'⟩
    obtain ⟨m, hm, rfl⟩ := first z H hdep e he hφ s hs
    obtain ⟨m', hm', heq⟩ := first w H' hdep' e' he' hφ' _ hs'
    obtain ⟨i, hi⟩ :=
      chain_length (code_strictMono z) (lengths_add_one z) hdep e he L m hm hL
    rw [heq] at hL
    obtain ⟨j, hj⟩ :=
      chain_length (code_strictMono w) (lengths_add_one w) hdep' e' he' L m' hm' hL
    obtain ⟨-, hagree⟩ := code_inj (lowest_digit (hi.symm.trans hj))
    refine ⟨m, ?_, by simp only [t, dif_pos hm]⟩
    by_contra hlt
    exact hN (hagree N (by simpa using hlt))
  · -- `F_φ(X) = F_φ(X ∩ A)`, because dependence is closed under intersection
    refine fill_congr g ((hdep ⟨φ, hφ⟩).inter (hdep' ⟨φ, hφ'⟩)) fun χ hχ ho => ?_
    exact ⟨fun h => ⟨h, ⟨hχ.1, ho⟩, hχ.2⟩, fun h => h.1⟩

/-- If infinitely many sentences are constant, `Y_k` is isomorphic to a reference graph. -/
theorem queue_isReferenceGraph {Val : Set ℕ → ℕ → Prop} (hinf : {φ | Constant Val φ}.Infinite)
    {k : ℕ → ℕ} (hk : ∀ m, 1 ≤ m → 1 ≤ k m) :
    ∃ φ H, IsReferenceGraph Val φ H ∧ Isomorphic (Queue k) H.arrow := by
  -- put different constant sentences on the vertices
  let r : QueueVertex k → ℕ × ℕ := fun v => (block v, place v)
  have hr : Function.Injective r := by
    rintro (m | ⟨m, i, hi⟩) (m' | ⟨m', i', hi'⟩) h <;>
      simp only [r, block, place, Prod.mk.injEq] at h <;> obtain ⟨rfl, h⟩ := h
    · rfl
    · omega
    · omega
    · subst h; rfl
  let s : QueueVertex k → ℕ := fun v => hinf.natEmbedding _ (Nat.pairEquiv (r v))
  have hs : Function.Injective s := fun v w h =>
    hr (Nat.pairEquiv.injective ((hinf.natEmbedding _).injective (Subtype.ext h)))
  have hconst : ∀ v, Constant Val (s v) := fun v => (hinf.natEmbedding _ (Nat.pairEquiv (r v))).2
  let e : QueueVertex k ≃ range s := Equiv.ofInjective s hs
  let H : SentenceGraph := ⟨range s, fun a b => Queue k (e.symm a) (e.symm b)⟩
  have he : ∀ v w, H.arrow (e v) (e w) ↔ Queue k v w := fun v w => by simp [H]
  refine ⟨s (q 0), H, ⟨⟨⟨q 0, rfl⟩, fun ψ => ?_⟩, ?_⟩, e, he⟩
  · obtain ⟨v, rfl⟩ := e.surjective ψ
    exact (queue_reachable hk v).lift e fun a b h => (he a b).2 h
  · rintro ⟨_, v, rfl⟩
    exact (hconst v).mono (empty_subset _)

/-- An isomorphic copy of an acyclic graph is acyclic. -/
theorem Isomorphic.acyclic {V W : Type} {E : V → V → Prop} {F : W → W → Prop}
    (h : Isomorphic E F) (hE : Acyclic E) : Acyclic F := by
  obtain ⟨e, he⟩ := h
  intro w hw
  refine hE (e.symm w) (hw.lift e.symm fun a b hab => (he _ _).1 ?_)
  simpa using hab

/-! ## Part 4. Results -/

/-- **Main theorem.**  Let the truth conditions `Val` be given, whatever they are.  There is a strictly
increasing `k` such that every reference graph of a sentence that is isomorphic to the stretched queue
`Y_k` has an acceptable decoration. -/
theorem stretched_queue_has_decoration (Val : Set ℕ → ℕ → Prop) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ (φ : ℕ) (H : SentenceGraph), IsReferenceGraph Val φ H → Isomorphic (Queue k) H.arrow →
        ∃ d, IsAcceptableDecoration Val H d := by
  obtain ⟨g, hg⟩ := exists_closedValuation Val
  by_contra hno
  have bad : ∀ z : Set ℕ, ∃ φ, Witness Val g z φ := by
    intro z
    by_contra hz
    refine hno ⟨lengths z, lengths_strictMono z, fun φ H hH hiso => ?_⟩
    refine exists_decoration hg hH.2 (hiso.acyclic (queue_acyclic _)) fun ψ hψ => ?_
    by_contra hsup
    exact hz ⟨ψ, H, hH.2, hiso, ψ.2, hψ, hsup⟩
  choose w hw using bad
  exact Function.cantor_injective w fun z z' h => witness_unique (hw z) (h ▸ hw z')

/-- **Corollary.**  Suppose that infinitely many sentences do not depend on how the truth predicate is
read.  Then there is a directed graph without cycles that contains Yablo's graph as a finitary minor
and is isomorphic to a reference graph of some sentence, but is not isomorphic to a reference graph of
any r-paradoxical sentence. -/
theorem yablo_minor_not_paradoxical (Val : Set ℕ → ℕ → Prop)
    (hinf : {φ : ℕ | ∀ X Y : Set ℕ, Val X φ ↔ Val Y φ}.Infinite) :
    ∃ (V : Type) (E : V → V → Prop),
      Acyclic E ∧ HasFinitaryYabloMinor E ∧
      (∃ φ H, IsReferenceGraph Val φ H ∧ Isomorphic E H.arrow) ∧
      ¬ ∃ φ H, IsRParadoxical Val φ ∧ IsReferenceGraph Val φ H ∧ Isomorphic E H.arrow := by
  obtain ⟨k, hk, hdec⟩ := stretched_queue_has_decoration Val
  have hpos : ∀ m, 1 ≤ m → 1 ≤ k m := fun m hm => hm.trans (hk.id_le m)
  have hsub : {φ : ℕ | ∀ X Y : Set ℕ, Val X φ ↔ Val Y φ} ⊆ {φ | Constant Val φ} :=
    fun φ h X => h X (X ∩ ∅)
  have hinf' := hinf.mono hsub
  refine ⟨QueueVertex k, Queue k, queue_acyclic k, queue_minor hpos,
    queue_isReferenceGraph hinf' hpos, ?_⟩
  rintro ⟨φ, H, hpar, hH, hiso⟩
  exact hpar H hH (hdec φ H hH hiso)

end StretchedQueue

#print axioms StretchedQueue.stretched_queue_has_decoration
#print axioms StretchedQueue.yablo_minor_not_paradoxical

namespace StretchedQueue

/-- At most countably many parameters allow even one reference graph
    of the prescribed shape without an acceptable decoration. -/
theorem countable_exceptions (Val : Set ℕ → ℕ → Prop) :
    Set.Countable {z : Set ℕ | ∃ (φ : ℕ) (H : SentenceGraph),
      IsReferenceGraph Val φ H ∧ Isomorphic (Queue (lengths z)) H.arrow ∧
      ¬ ∃ d, IsAcceptableDecoration Val H d} := by
  obtain ⟨g, hg⟩ := exists_closedValuation Val
  have small : Set.Countable {z : Set ℕ | ∃ ψ, Witness Val g z ψ} := by
    let B := {z : Set ℕ | ∃ ψ, Witness Val g z ψ}
    have existsWitness : ∀ z : B, ∃ ψ, Witness Val g z.val ψ := fun z => z.property
    choose w hw using existsWitness
    have inj : Function.Injective w := by
      intro z z' heq
      exact Subtype.ext (witness_unique (hw z) (heq ▸ hw z'))
    exact inj.countable
  apply small.mono
  rintro z ⟨φ, H, href, hiso, hno⟩
  by_contra h
  apply hno
  apply exists_decoration hg href.2 (hiso.acyclic (queue_acyclic _))
  intro ψ hp
  by_contra hsup
  exact h ⟨ψ, H, href.2, hiso, ψ.2, hp, hsup⟩

end StretchedQueue

#print axioms StretchedQueue.countable_exceptions

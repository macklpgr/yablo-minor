# A Yablo minor without a paradox

Mack Grenfell · 29 December 2026

[Paper](paper/main.pdf) · [TeX](paper/main.tex) · [Hexagon 2612.11321v1](https://hexagonmath.org/2612.11321v1) · [Interactive explanation](https://mackgrenfell.com/writing/yablo)

Each person in an endless queue says everyone behind them is lying. There is no consistent way to decide who is telling the truth. What if we put a finite chain of messengers in front of each speaker?

Folding up the chains gives back Yablo’s graph. Even so, we can choose their lengths so that **every** valid labelling by sentences in a fixed countable language has a consistent assignment of truth values. The proof encodes an infinite binary string in the lengths. At most countably many strings can fail.

This refutes the sufficiency direction of [Beringer and Schindler’s Conjecture 4.24](https://epub.ub.uni-muenchen.de/68793/1/graphtheoretic_analysis_of_the_semantic_paradoxes.pdf#page=33) under their definition of a reference graph, which permits unused arrows. The canonical version remains open here.

## Check the proof

The [Lean file](lean/StretchedQueue.lean) and package manifest are the ones published with Hexagon v1. With elan installed, run these commands from the repository root.

```sh
cd lean
lake exe cache get
lake build StretchedQueue
lake env lean StretchedQueue.lean
```

Lean and Mathlib are pinned to 4.33.1. Compare the three axiom lists with [the recorded output](lean/audit-output.txt).

* `stretched_queue_has_decoration` chooses lengths after the language is fixed.
* `yablo_minor_not_paradoxical` assumes infinitely many sentences with constant truth values so that the graph can be realised. It proves the counterexample.
* `countable_exceptions` bounds the set of binary strings admitting any failing labelling.

The formal proof uses Choice. The argument in ZF alone, the comparison for arithmetically definable lengths and the interpretation of the published conjecture are outside the Lean check.

## Edition and review

The [release](https://github.com/macklpgr/yablo-minor/releases/tag/v1.0.0) contains the exact PDF and source archive served by Hexagon. In the repository, the archive’s ancillary files are under `lean/` and the audit log has the extension `.txt`.

Mack Grenfell directed the project. Claude developed the mathematics and the initial Lean proof. OpenAI Codex combined the two drafts, formalised the countable exception bound and ran the checks. No human expert has reviewed the proof or the interpretation of the conjecture. Please open an issue with any correction or earlier result.

The [code](LICENSE) is available under the MIT licence and the [paper](paper/LICENSE) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

# The textbook Weak ETH implies OpenAI's multitape WeakETH

`Challenge.lean` states, with `sorry`:

```lean
theorem WeakETHBridge.siteWeakETH_implies_openAI_WeakETH :
    OMA.S_weak_exponential_time_hypothesis.SiteWeakETH →
      OAI.Computability.MultitapeWeakETH.WeakETH
```

`SiteWeakETH` is the textbook Weak ETH for 3-SAT on Mathlib's `TM2` machines.
`WeakETH` is copied verbatim from openai/math@3344da5
(`lean/ComparatorChallenges/MultitapeWeakETH.lean`, lines 19–175). It is the
hypothesis of OpenAI's comparator-certified `main_of_weakETH`, the
Ω(n·√log n) lower bound for multitape integer multiplication. So that lower
bound also holds under the textbook statement.

`Solution.lean` proves the theorem using only `propext`, `Classical.choice`,
and `Quot.sound`.

Earlier version: https://github.com/borkchop/weak-eth-bridge (a single, non-module file, Lean v4.33.1). Its
`end-to-end/` directory uses Lean v4.34.1 with OpenAI's pins and imports OpenAI's challenge file unchanged.

## Layout

| Path | Contents |
|---|---|
| `Challenge.lean` | The statement (Mathlib-only imports). |
| `Solution.lean` | The proof of the headline theorem. |
| `WeakETHBridge/Defs.lean` | A proof-side copy of the Challenge definitions. Comparator checks that the two copies are identical. |
| `WeakETHBridge/Bridge.lean` | Stage A: reduction to a simulation hypothesis. |
| `WeakETHBridge/Sim.lean` | Stage B: multitape machines simulated on `FinTM2`. |
| `WeakETHBridge/Compose.lean` | Stage C1: composing `FinTM2` machines, with time bounds that add. |
| `WeakETHBridge/ReEnc.lean` | Stage C2a–b: the CNF re-encoding, and the reduction to its computability. |
| `WeakETHBridge/Poly.lean`, `WeakETHBridge/C2c.lean` | Stage C2c: the re-encoder runs in polynomial time. |
| `vendor/` | 95 modules of anthropics/formal-math@487d559 `eth/proof` (Apache-2.0). Patches are listed in `vendor/PATCHES.md`. |

## Checking

```text
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

## Credits

- OpenAI, for the definitions (openai/math, Apache-2.0).
- Anthropic, for the Groundwork toolkit (anthropics/formal-math, Apache-2.0).
- The MIT Hardness Group (arXiv:2611.02650), for background on the Weak ETH.
- sturdy4days, for reviewing Stage A.

Written with AI assistance (Claude Code), with research support from Grok.

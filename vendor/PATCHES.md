# Changes to the vendored files (anthropics/formal-math@487d559, eth/proof, Apache-2.0)

The 95 modules listed in modules.json are copied unchanged, except for the edits below. These first edits were made to compile on
Lean v4.34.1 / Mathlib d13f23b (the openai/math pin). Each edit adapts a proof to a Mathlib API change;
no statement was changed.

- networks/Groundwork/Cross/Bit.lean, `abs_prod_le_one`: `prod_le_one` renamed to `prod_le_one₀`
  (Mathlib renamed the version with a nonnegativity hypothesis).
- machines/StepMachines/Prog/GridLoop.lean (3 places) and networks/Groundwork/Grid/Size.lean (2 places):
  `prod_le_prod` renamed to `prod_le_prod₀`.
- machines/ToTuring/Lib/List1.lean (3 places) and machines/ToTuring/Lib/List3.lean: `simp [ih, hfe]` replaced by `simp_all` in the
  `induction l x` step after `cases hfe : f x e` (simp now rewrites `bif` to `if` first).

## Further changes for Lean v4.37.0-rc1 / Mathlib v4.37.0-rc1 (Palomar port)

These edits are on top of the ones above. Each one adapts a proof to a Lean, Mathlib or Batteries API change.
No statement was changed.

- consequences/WidthK/Decode.lean, `clauseDec_blk`: `List.filterMap_congr key` became `List.filterMap_congr rfl key`
  (the lemma now takes an equality of the two lists first).
- machines/StepMachines/Math/SparsifyCount.lean: `(Real.exp_nat_mul x D).symm` became `(Real.exp_natCast_mul D x).symm`
  (renamed, with the arguments reordered).
- machines/ToTuring/Closure/Cases.lean (15 occurrences): `code` became `TM.code`. Lean core now has a root-level `code`
  (Verso docstrings), which made the bare name ambiguous.
- machines/ToTuring/Lib/Bool.lean: removed the `@[fun_prop]` attribute from `PolyT.decide_eq_true` and
  `PolyT.decide_eq_false`. The theorems are unchanged. In this Lean `decide` is `@[implicit_reducible]`. While trying
  `decide_eq_true` on a goal `decide (f x = g x)`, `fun_prop` unfolded `decide` and threw an exception instead of
  moving on to `decide_eq`. With these two lemmas out of `fun_prop`'s set, `decide_eq` applies as before
  (`decide_eq` with an `EqT Bool` instance covers their cases).
- machines/ToTuring/Lib/Nat1b.lean: added `public import Mathlib.Data.Nat.Bitwise`, which `Nat.testBit_eq_inth` needs
  and which is no longer imported transitively.

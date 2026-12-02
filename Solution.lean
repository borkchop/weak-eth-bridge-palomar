/-
Copyright 2026 Daniel Borkhus. Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import WeakETHBridge.C2c

/-!
# Proof of the headline theorem

`WeakETHBridge.C2c.siteWeakETH_implies_openAI_WeakETH_unconditional` (the proof development under
`WeakETHBridge/`) proves the statement of `Challenge.lean`; Comparator checks that the declaration
below has exactly the statement of its counterpart in `Challenge.lean` and uses only the permitted
axioms.
-/

public section

/-- **The textbook Weak ETH implies OpenAI's `WeakETH`.** -/
theorem WeakETHBridge.siteWeakETH_implies_openAI_WeakETH :
    OMA.S_weak_exponential_time_hypothesis.SiteWeakETH →
      OAI.Computability.MultitapeWeakETH.WeakETH :=
  WeakETHBridge.C2c.siteWeakETH_implies_openAI_WeakETH_unconditional

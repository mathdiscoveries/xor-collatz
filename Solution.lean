/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XorCollatz

/-!
# Palomar Solution: XOR Collatz

Direct pure-kernel re-export of `XorCollatz` (including `XorCollatz.PaperDraft2`)
proving the 6 compared headline theorems stated in `Challenge.lean` (which intentionally
holds 6 `sorry` specification placeholders per the Palomar Comparator interface). This file
and the active modules imported by `XorCollatz.lean` use zero `sorry`, zero `native_decide`,
and standard axioms (`propext`, `Classical.choice`, `Quot.sound`) only (the legacy sources `XorCollatz/Basic.lean`, `XorCollatz/Parity.lean`, and `XorCollatz/Walk.lean` are not imported by `XorCollatz.lean`, not built by the default targets, and not audited).
-/

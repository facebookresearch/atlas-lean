/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Biophysics.DaynekaGargJusko

/-!
# Positivity and invariant bounds for indirect-response models

Global existence, uniqueness on `[0, ∞)`, positivity, model-by-model invariant bounds and the
return to baseline for the four Dayneka–Garg–Jusko indirect-response models, stated for the
solutions `IsSolution` of `Domains.Biology.Biophysics.DaynekaGargJusko`.

Sources: W. Krzyzanski and W. J. Jusko, *Mathematical formalism for the properties of four basic
models of indirect pharmacodynamic responses*, J. Pharmacokinet. Biopharm. 25 (1997) 107–123,
doi:10.1023/A:1025723927981 (not read; unverified); N. L. Dayneka, V. Garg and W. J. Jusko,
*Comparison of four basic models of indirect pharmacodynamic responses*, J. Pharmacokinet.
Biopharm. 21 (1993) 457–478, doi:10.1007/BF01061691 (not read; unverified).
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.IndirectResponseBoundsWanted

open Domains.Biology.Biophysics.IndirectResponse
open WantedExt.Biology.Biophysics.DaynekaGargJuskoWanted
open Filter Topology Set

/-- **Positivity and invariant bounds for indirect-response models.**
Let the concentration profile $C$ be continuous on $[0, \infty)$ with $C(t) \ge 0$ for $t \ge 0$,
let $k_{in}, k_{out} > 0$ and $IC_{50}, SC_{50}, \gamma, S_{\max} > 0$, and let
$R_0 = k_{in}/k_{out}$ (`baseline`). Let $0 < I_{\max} \le 1$, and assume moreover
$I_{\max} < 1$ for Model II. Then model `m` has a solution $R$ in the sense of `IsSolution` (so
$R(0) = R_0$ and $R$ has the model's two-sided derivative at every $t \ge 0$), any two such
solutions agree at every $t \ge 0$, and every such solution satisfies, for every $t \ge 0$,
$R(t) > 0$ and

- Model I: $(1 - I_{\max}) R_0 \le R(t) \le R_0$;
- Model II: $R_0 \le R(t) \le R_0 / (1 - I_{\max})$;
- Model III: $R_0 \le R(t) \le (1 + S_{\max}) R_0$;
- Model IV: $R_0 / (1 + S_{\max}) \le R(t) \le R_0$.

Moreover, if $C(t) \to 0$ as $t \to \infty$, then $R(t) \to R_0$ as $t \to \infty$.

Sources:
- [W. Krzyzanski and W. J. Jusko, *Mathematical formalism for the properties of four basic models
  of indirect pharmacodynamic responses* (the response bounds and the return to
  baseline)][krzyzanski1997indirectresponse] (not read; unverified).
- [N. L. Dayneka, V. Garg and W. J. Jusko, *Comparison of four basic models of indirect
  pharmacodynamic responses* (Models I–IV)][dayneka1993indirectresponse] (not read;
  unverified). -/
public theorem_wanted isSolution_existsUnique_pos_bounds (m : Model) (C : ℝ → ℝ)
    (kin kout IC50 SC50 γ Imax Smax : ℝ)
    (hC : ContinuousOn C (Ici 0)) (hCnn : ∀ t, 0 ≤ t → 0 ≤ C t)
    (hkin : 0 < kin) (hkout : 0 < kout)
    (hIC : 0 < IC50) (hSC : 0 < SC50) (hγ : 0 < γ)
    (hImax0 : 0 < Imax) (hImax1 : Imax ≤ 1) (hSmax : 0 < Smax)
    (hImaxII : m = .II → Imax < 1) :
    (∃ R : ℝ → ℝ, IsSolution m C R kin kout IC50 SC50 γ Imax Smax) ∧
      (∀ R₁ R₂ : ℝ → ℝ, IsSolution m C R₁ kin kout IC50 SC50 γ Imax Smax →
        IsSolution m C R₂ kin kout IC50 SC50 γ Imax Smax → ∀ t, 0 ≤ t → R₁ t = R₂ t) ∧
      ∀ R : ℝ → ℝ, IsSolution m C R kin kout IC50 SC50 γ Imax Smax →
        (∀ t, 0 ≤ t → 0 < R t ∧
          (m = .I → (1 - Imax) * baseline kin kout ≤ R t ∧ R t ≤ baseline kin kout) ∧
          (m = .II → baseline kin kout ≤ R t ∧ R t ≤ baseline kin kout / (1 - Imax)) ∧
          (m = .III → baseline kin kout ≤ R t ∧ R t ≤ (1 + Smax) * baseline kin kout) ∧
          (m = .IV → baseline kin kout / (1 + Smax) ≤ R t ∧ R t ≤ baseline kin kout)) ∧
        (Tendsto C atTop (𝓝 0) → Tendsto R atTop (𝓝 (baseline kin kout)))

end WantedExt.Biology.Biophysics.IndirectResponseBoundsWanted

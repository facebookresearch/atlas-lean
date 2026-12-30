/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Classical.TwoSexViability
import Mathlib.Tactic.Linarith

/-!
# Opposing additive selection in the two sexes
-/

public section

namespace MathlibExt.Biology.PopulationGenetics.Classical.TwoSexViability

/-- Under random mating and Mendelian segregation at a biallelic autosomal locus, let
$s_f,s_m \in (0,1)$. In genotype order $A_1A_1,A_1A_2,A_2A_2$, the female viabilities are
$(1-s_f,1-s_f/2,1)$ and the male viabilities are $(1,1-s_m/2,1-s_m)$. The coordinates of
`step` are the female and male frequencies of $A_1$, respectively.

If $s_f/(1+s_f) < s_m < s_f/(1-s_f)$, both $(0,0)$ and $(1,1)$ are unstable fixed points.
For each point, some $ε>0$ admits initial states arbitrarily close to that point in the unit
square with an iterate at Euclidean distance greater than $ε$ from it.

Source: J. F. Kidwell, M. T. Clegg, F. M. Stewart and T. Prout, "Regions of stable equilibria
for models of differential selection in the two sexes under random mating", *Genetics* 85
(1977), 171–183, <https://doi.org/10.1093/genetics/85.1.171>: abstract; p. 173, "Opposing
additive selection" (the parametrization, with $s_m, s_f \in (0, 1)$); pp. 174–175 and Figure 1
(the region of polymorphic equilibria, weak selection and the lethal case); p. 178, (7a) and
(7b) (the instability of the trivial equilibria, here with $h_m = h_f = \frac12$); p. 180 (the
same conditions when $h_m + h_f = 1$). -/
theorem opposing_additive_instability {sf sm : ℝ} (hf : sf ∈ Set.Ioo 0 1) (hm : sm ∈ Set.Ioo 0 1)
    (hlo : sf / (1 + sf) < sm) (hhi : sm < sf / (1 - sf)) :
    let T := step ![1 - sf, 1] ![1 - sf / 2, 1 - sm / 2] ![1, 1 - sm]
    ∀ z : EuclideanSpace ℝ (Fin 2), z = 0 ∨ z = !₂[1, 1] →
      T z = z ∧ ∃ ε > 0, ∀ δ > 0, ∃ x ∈ square, dist x z < δ ∧
        ∃ n : ℕ, ε < dist (T^[n] x) z := by
  have threshold (s t : ℝ) (hs : s < 1) :
      1 < (1 - t / 2) / (2 * 1) + (1 - s / 2) / (2 * (1 - s)) ↔ t < s * (1 + t) := by
    rw [← sub_lt_iff_lt_add', lt_div_iff₀ (mul_pos two_pos (sub_pos.mpr hs))]
    constructor <;> intro h <;> linarith
  obtain ⟨_, _, h₀, h₁⟩ := monomorphic_stability ![1 - sf, 1] ![1 - sf / 2, 1 - sm / 2]
    ![1, 1 - sm] (by intro i; fin_cases i <;> simp [hf.2])
    (by intro i; fin_cases i <;> simp <;> linarith [hf.2, hm.2])
    (by intro i; fin_cases i <;> simp [hm.2])
  intro T z hz
  rcases hz with rfl | rfl
  · exact ⟨h₀.1, h₀.2.2.2.2.2 ((threshold sm sf hm.2).2
      ((div_lt_iff₀ (add_pos zero_lt_one hf.1)).mp hlo))⟩
  · have h := (lt_div_iff₀ (sub_pos.mpr hf.2)).mp hhi
    exact ⟨h₁.1, h₁.2.2.2.2.2 (by rw [add_comm]; exact (threshold sf sm hf.2).2 (by linarith))⟩

end MathlibExt.Biology.PopulationGenetics.Classical.TwoSexViability

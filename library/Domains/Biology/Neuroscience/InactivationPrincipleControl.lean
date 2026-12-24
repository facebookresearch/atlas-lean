/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inactivation under an absolute-work cost

At a fixed state, keep the smooth part of the mechanical Hamiltonian separate from the
absolute joint powers. On a single control slice its smooth derivative is the switching
signal `ψ`. Linearizing the smooth part **at the applied torque**, not linearizing the
absolute value at its kink, gives the pointwise maximum condition, including at the box
constraints. For a positive cost multiplier `p₀ > 0`, a continuous switching signal cannot
cross from one active sign to the other instantaneously while the joint velocity stays nonzero.

We use the nonnegative multiplier `p₀ = -λ` of the maximized Hamiltonian. The results
concern its maximizers and canonical adjoint right-hand sides; they do not assert a
maximum principle or the existence of an optimal trajectory.
-/

@[expose] public section

namespace AbsoluteWorkControl

open Set Filter
open scoped Topology

local notation "J[" n "]" => (Fin n → ℝ)

/-- At a fixed configuration and joint velocity `ω`, the smooth part of the mechanical
Hamiltonian at torque `u` is `p · ω + q · accel(u) - p₀ comfort(u)`. The vectors `p,q`
are the position and velocity costates; this formula needs no sign or smoothness assumption.
Sources: Berret et al., *The inactivation principle* (2008), Eqs. (7), (17), (19),
https://doi.org/10.1371/journal.pcbi.1000194. -/
noncomputable def smoothPart {n : ℕ} (p₀ : ℝ) (ω p q : J[n]) (accel : J[n] → J[n])
    (comfort : J[n] → ℝ) (u : J[n]) : ℝ := (∑ i, (p i * ω i + q i * accel u i)) - p₀ * comfort u

/-- For finitely many joints, the maximized-Hamiltonian convention gives the objective
`p · ω + q · accel(u) - p₀ (comfort(u) + ∑ᵢ |ωᵢ uᵢ|)` at fixed state. Here `p,q` are
costates and `p₀ = -λ`; the expression is defined for all real inputs.
Sources: Berret et al., *The inactivation principle* (2008), Eqs. (6), (7), (17),
https://doi.org/10.1371/journal.pcbi.1000194. -/
noncomputable def hamiltonian {n : ℕ} (p₀ : ℝ) (ω p q : J[n]) (accel : J[n] → J[n])
    (comfort : J[n] → ℝ) (u : J[n]) : ℝ :=
  smoothPart p₀ ω p q accel comfort u - ∑ i, p₀ * |ω i| * |u i|

private theorem sum_update_coord {n : ℕ} (f : Fin n → ℝ → ℝ) (z : J[n]) (i : Fin n) (v : ℝ) :
    (∑ j, f j (Function.update z i v j)) =
      (∑ j ∈ Finset.univ.erase i, f j (z j)) + f i v := by
  rw [← Finset.sum_erase_add Finset.univ (fun j => f j (Function.update z i v j))
    (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- If `u` lies in the joint torque box `[lo,hi]` and maximizes the full Hamiltonian
there, then, for any joint `i`, `uᵢ` maximizes `S(v) - p₀ |ωᵢ| |v|` on `[loᵢ,hiᵢ]`.
Here `S` evaluates the full smooth part after replacing only `uᵢ` by `v`, so coupling
between controls in the acceleration or comfort cost is retained.
Sources: Berret et al., *The inactivation principle* (2008), Eqs. (17)–(20),
https://doi.org/10.1371/journal.pcbi.1000194; box restriction derived here. -/
theorem isMaxOn_joint {n : ℕ} {p₀ : ℝ} {ω p q u lo hi : J[n]} {accel : J[n] → J[n]}
    {comfort : J[n] → ℝ}
    (hu : u ∈ Icc lo hi) (hm : IsMaxOn (hamiltonian p₀ ω p q accel comfort) (Icc lo hi) u)
    (i : Fin n) : IsMaxOn (fun v => smoothPart p₀ ω p q accel comfort (Function.update u i v) -
      p₀ * |ω i| * |v|) (Icc (lo i) (hi i)) (u i) := by
  apply isMaxOn_iff.mpr
  intro v hv
  have hbox : Function.update u i v ∈ Icc lo hi := by
    constructor <;> intro j <;> by_cases hji : j = i
    · subst j; simpa using hv.1
    · simpa [Function.update_of_ne hji] using hu.1 j
    · subst j; simpa using hv.2
    · simpa [Function.update_of_ne hji] using hu.2 j
  have h := isMaxOn_iff.mp hm _ hbox
  have hsum := sum_update_coord (fun j z => p₀ * |ω j| * |z|) u i v
  have hbase := sum_update_coord (fun j z => p₀ * |ω j| * |z|) u i (u i)
  simp only [Function.update_eq_self] at hbase ⊢
  simp only [hamiltonian] at h
  linarith

-- Compare a maximizing torque u with the segment from u to an arbitrary feasible v.
-- The chord of the absolute value majorizes it and agrees with it at the starting point.
private theorem linearized_le {S : ℝ → ℝ} {lo hi c u v ψ : ℝ} (hc : 0 ≤ c)
    (hu : u ∈ Icc lo hi) (hv : v ∈ Icc lo hi) (hd : HasDerivAt S ψ u)
    (hm : IsMaxOn (fun z => S z - c * |z|) (Icc lo hi) u) :
    ψ * (v - u) ≤ c * (|v| - |u|) := by
  let F := fun t : ℝ => S (u + t * (v - u)) - c * (|u| + t * (|v| - |u|))
  have hF : IsMaxOn F (Icc 0 1) 0 := by
    apply isMaxOn_iff.mpr
    intro t ht
    have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hz : (1 - t) * u + t * v ∈ Icc lo hi :=
      (convex_Icc lo hi : Convex ℝ (Icc lo hi)) hu hv ht' ht.1 (by ring)
    have ha := abs_add_le ((1 - t) * u) (t * v)
    rw [abs_mul, abs_mul, abs_of_nonneg ht', abs_of_nonneg ht.1] at ha
    have he : u + t * (v - u) = (1 - t) * u + t * v := by ring
    have h := isMaxOn_iff.mp hm _ hz
    dsimp [F]; rw [he]; simp only [zero_mul, add_zero]
    nlinarith [mul_le_mul_of_nonneg_left ha hc]
  have dpath (z w : ℝ) : HasDerivAt (fun t : ℝ => z + t * (w - z)) (w - z) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w - z)).const_add z
  have hd' : HasDerivAt S ψ (u + 0 * (v - u)) := by simpa using hd
  have dF : HasDerivAt F (ψ * (v - u) - c * (|v| - |u|)) 0 :=
    (hd'.comp 0 (dpath u v)).sub ((dpath |u| |v|).const_mul c)
  have ht : (1 : ℝ) ∈ posTangentConeAt (Icc 0 1) 0 := by
    simpa using sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc (0 : ℝ) 1 : Convex ℝ (Icc (0 : ℝ) 1)).segment_subset
        (by norm_num) (by norm_num) : segment ℝ (0 : ℝ) 1 ⊆ Icc 0 1)
  have h := hF.isLocalMaxOn.hasFDerivWithinAt_nonpos dF.hasFDerivAt.hasFDerivWithinAt ht
  exact sub_nonpos.mp (by simpa using h)

/-- Let `p₀ ≥ 0` and `u ∈ [lo,hi]`. Suppose the payoff `S` is concave on the interval and
differentiable at `u` with derivative `ψ`. Then maximizing `S(v) - p₀ |ω| |v|` at `u` is
equivalent to maximizing `ψ v - p₀ |ω| |v|` there. This keeps the absolute-value kink
and includes extrema at torque bounds; it is not an unconstrained stationarity equation.
Sources: Berret et al., *The inactivation principle* (2008), Eqs. (17), (18), (20),
https://doi.org/10.1371/journal.pcbi.1000194; constrained variational form derived here. -/
theorem isMaxOn_iff_linearized {S : ℝ → ℝ} {lo hi p₀ ω u ψ : ℝ} (hp : 0 ≤ p₀)
    (hu : u ∈ Icc lo hi) (hs : ConcaveOn ℝ (Icc lo hi) S) (hd : HasDerivAt S ψ u) :
    IsMaxOn (fun v => S v - p₀ * |ω| * |v|) (Icc lo hi) u ↔
    IsMaxOn (fun v => ψ * v - p₀ * |ω| * |v|) (Icc lo hi) u := by
  constructor
  · intro hm
    apply isMaxOn_iff.mpr
    intro v hv
    linarith [linearized_le (mul_nonneg hp (abs_nonneg ω)) hu hv hd hm]
  · intro hm
    apply isMaxOn_iff.mpr
    intro v hv
    have h := isMaxOn_iff.mp hm v hv
    have htan : S v - S u ≤ ψ * (v - u) := by
      rcases lt_trichotomy u v with huv | rfl | hvu
      · have he := hs.slope_le_of_hasDerivAt hu hv huv hd
        rw [slope_def_field] at he
        exact (div_le_iff₀ (sub_pos.mpr huv)).mp he
      · simp
      · have he := hs.le_slope_of_hasDerivAt hv hu hvu hd
        rw [slope_def_field] at he
        linarith [(le_div_iff₀ (sub_pos.mpr hvu)).mp he]
    linarith only [h, htan]

/-- Suppose zero and `u` lie in `[lo,hi]`, `p₀ ≥ 0`, and `S` is concave on `[lo,hi]`
with derivative `ψ` at `u`. Then `u` maximizes `S(v) - p₀ |ω| |v|` precisely when its
linearized score `ψ u - p₀ |ω| |u|` is at least the largest score at `lo`, zero and `hi`.
This includes both equality thresholds, where the linearized score can have a flat face.
Sources: Berret et al., *The inactivation principle* (2008), Eqs. (17)–(20);
three-candidate test derived here, https://doi.org/10.1371/journal.pcbi.1000194. -/
theorem isMaxOn_iff_three_scores {S : ℝ → ℝ} {lo hi p₀ ω u ψ : ℝ} (hp : 0 ≤ p₀)
    (hz : 0 ∈ Icc lo hi) (hu : u ∈ Icc lo hi) (hs : ConcaveOn ℝ (Icc lo hi) S)
    (hd : HasDerivAt S ψ u) : IsMaxOn (fun v => S v - p₀ * |ω| * |v|) (Icc lo hi) u ↔
      max 0 (max (ψ * lo - p₀ * |ω| * |lo|) (ψ * hi - p₀ * |ω| * |hi|)) ≤
        ψ * u - p₀ * |ω| * |u| := by
  rw [isMaxOn_iff_linearized hp hu hs hd, isMaxOn_iff, max_le_iff, max_le_iff]
  constructor
  · intro h
    exact ⟨by simpa using h 0 hz, h lo (left_mem_Icc.mpr (hz.1.trans hz.2)),
      h hi (right_mem_Icc.mpr (hz.1.trans hz.2))⟩
  · rintro ⟨hzero, hleft, hright⟩ v hv
    rw [abs_of_nonpos hz.1] at hleft
    rw [abs_of_nonneg hz.2] at hright
    rcases le_total 0 v with hv' | hv'
    · rw [abs_of_nonneg hv']
      rcases le_total (p₀ * |ω|) ψ with hc | hc
      · nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hv.2)]
      · nlinarith [mul_nonneg (sub_nonneg.mpr hc) hv']
    · rw [abs_of_nonpos hv']
      rcases le_total 0 (ψ + p₀ * |ω|) with hc | hc
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos hc hv']
      · nlinarith [mul_nonpos_of_nonpos_of_nonneg hc (sub_nonneg.mpr hv.1)]

private theorem active_signs {S : ℝ → ℝ} {lo hi p₀ ω u ψ : ℝ} (hp : 0 ≤ p₀)
    (hz : 0 ∈ Icc lo hi) (hu : u ∈ Icc lo hi) (hd : HasDerivAt S ψ u)
    (hm : IsMaxOn (fun v => S v - p₀ * |ω| * |v|) (Icc lo hi) u) :
    (0 < u → p₀ * |ω| ≤ ψ) ∧ (u < 0 → ψ ≤ -(p₀ * |ω|)) := by
  have h := linearized_le (mul_nonneg hp (abs_nonneg ω)) hu hz hd hm
  simp only [zero_sub, abs_zero] at h
  constructor
  · intro hpos; rw [abs_of_pos hpos] at h
    by_contra! hlt
    nlinarith [mul_pos (sub_pos.mpr hlt) hpos]
  · intro hneg; rw [abs_of_neg hneg] at h
    by_contra! hlt
    nlinarith [mul_pos (sub_pos.mpr hlt) (neg_pos.mpr hneg)]

/-- If `p₀ ≥ 0`, zero and the applied torque `u` belong to the torque interval `[lo,hi]`,
`S` has derivative `ψ` at `u`, and `u` maximizes `S(v) - p₀ |ω| |v|` on that interval,
then `|ψ| < p₀ |ω|` forces `u = 0`. No claim of uniqueness is made at equality.
Sources: Berret et al., *The inactivation principle* (2008), Eq. (20) and Theorem 2,
https://doi.org/10.1371/journal.pcbi.1000194. -/
theorem torque_eq_zero_of_lt {S : ℝ → ℝ} {lo hi p₀ ω u ψ : ℝ} (hp : 0 ≤ p₀)
    (hz : 0 ∈ Icc lo hi) (hu : u ∈ Icc lo hi) (hd : HasDerivAt S ψ u)
    (hm : IsMaxOn (fun v => S v - p₀ * |ω| * |v|) (Icc lo hi) u)
    (hgap : |ψ| < p₀ * |ω|) : u = 0 := by
  obtain ⟨hp', hn'⟩ := active_signs hp hz hu hd hm
  rcases lt_trichotomy u 0 with h | h | h
  · linarith [(abs_lt.mp hgap).1, hn' h]
  · exact h
  · linarith [(abs_lt.mp hgap).2, hp' h]

/-- On `[a,b]` with `a < b`, suppose the regular cost weight is `p₀ > 0`, zero is feasible,
and each `u(t)` is a feasible maximizer of `S(t,v) - p₀ |ω(t)| |v|` on `[lo,hi]`. Suppose
`S(t,·)` has derivative `ψ(t)` at `u(t)`, `ψ` and `ω` are continuous on `[a,b]`, and
`ω` never vanishes there. Opposite torque signs at the endpoints then force the torque
to vanish throughout a closed subinterval of positive length strictly between `a` and `b`.
Sources: Berret et al., *The inactivation principle* (2008), Theorem 2 (partial inactivation)
and Fig. 9, https://doi.org/10.1371/journal.pcbi.1000194; coordinate maximum formulation. -/
theorem exists_inactive_interval {a b lo hi p₀ : ℝ} {ω ψ u : ℝ → ℝ} {S : ℝ → ℝ → ℝ}
    (hab : a < b) (hp : 0 < p₀) (hz : 0 ∈ Icc lo hi)
    (hu : ∀ t ∈ Icc a b, u t ∈ Icc lo hi)
    (hd : ∀ t ∈ Icc a b, HasDerivAt (S t) (ψ t) (u t))
    (hm : ∀ t ∈ Icc a b, IsMaxOn (fun v => S t v - p₀ * |ω t| * |v|) (Icc lo hi) (u t))
    (hψ : ContinuousOn ψ (Icc a b)) (hω : ContinuousOn ω (Icc a b))
    (hn : ∀ t ∈ Icc a b, ω t ≠ 0) (hs : u a * u b < 0) :
    ∃ l r : ℝ, a < l ∧ l < r ∧ r < b ∧ ∀ t ∈ Icc l r, u t = 0 := by
  have hsign (t : ℝ) (ht : t ∈ Icc a b) :
      (0 < u t → 0 < ψ t) ∧ (u t < 0 → ψ t < 0) := by
    obtain ⟨hpos, hneg⟩ := active_signs hp.le hz (hu t ht) (hd t ht) (hm t ht)
    have hw := mul_pos hp (abs_pos.mpr (hn t ht))
    exact ⟨fun h => hw.trans_le (hpos h), fun h => (hneg h).trans_lt (neg_neg_of_pos hw)⟩
  have ha := hsign a (left_mem_Icc.mpr hab.le)
  have hb := hsign b (right_mem_Icc.mpr hab.le)
  have hex : ∃ c ∈ Icc a b, ψ c = 0 := by
    rcases mul_neg_iff.mp hs with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
    · exact intermediate_value_Icc' hab.le hψ ⟨(hb.2 hb').le, (ha.1 ha').le⟩
    · exact intermediate_value_Icc hab.le hψ ⟨(ha.2 ha').le, (hb.1 hb').le⟩
  obtain ⟨c, hc, he⟩ := hex
  have hci : c ∈ Ioo a b := by
    constructor
    · apply lt_of_le_of_ne hc.1; rintro rfl
      rcases mul_neg_iff.mp hs with ⟨h, _⟩ | ⟨h, _⟩
      · linarith [ha.1 h]
      · linarith [ha.2 h]
    · apply lt_of_le_of_ne hc.2; rintro rfl
      rcases mul_neg_iff.mp hs with ⟨_, h⟩ | ⟨_, h⟩
      · linarith [hb.2 h]
      · linarith [hb.1 h]
  have hnb := Icc_mem_nhds hci.1 hci.2
  have hevent : ∀ᶠ t in 𝓝 c, |ψ t| < p₀ * |ω t| :=
    ((hψ c hc).continuousAt hnb).abs.eventually_lt
      (continuousAt_const.mul ((hω c hc).continuousAt hnb).abs)
      (by simpa [he] using mul_pos hp (abs_pos.mpr (hn c hc)))
  obtain ⟨l, r, hlr, hsub⟩ := (hevent.and (Ioo_mem_nhds hci.1 hci.2)).exists_Ioo_subset
  obtain ⟨l', hll, hlc⟩ := exists_between hlr.1
  obtain ⟨r', hcr, hrr⟩ := exists_between hlr.2
  have hl' := hsub (show l' ∈ Ioo l r from ⟨hll, hlc.trans hlr.2⟩)
  have hr' := hsub (show r' ∈ Ioo l r from ⟨hlr.1.trans hcr, hrr⟩)
  refine ⟨l', r', hl'.2.1, hlc.trans hcr, hr'.2.2, ?_⟩
  intro t ht
  obtain ⟨hgap, ht'⟩ := hsub (show t ∈ Ioo l r from ⟨hll.trans_le ht.1, ht.2.trans_lt hrr⟩)
  exact torque_eq_zero_of_lt hp.le hz (hu t (Ioo_subset_Icc_self ht'))
    (hd t (Ioo_subset_Icc_self ht')) (hm t (Ioo_subset_Icc_self ht')) hgap

/-- **Partial inactivation for a joint of a mechanical system.** On `[a,b]`, `a < b`,
let `u(t)` lie in the fixed torque box `[lo,hi]` and maximize the full absolute-work
Hamiltonian there at each `t`, with `p₀ > 0`. Assume that zero is feasible for joint `i`;
that the smooth part, varying only its torque, has derivative `ψ(t)` at the applied torque;
and that `ψ(t)` and `ωᵢ(t)` are continuous, with `ωᵢ(t)` nowhere zero on `[a,b]`.
If `uᵢ(a) uᵢ(b) < 0`, then `uᵢ` is identically zero on a positive-length closed interval
strictly inside `(a,b)`. Accelerations and comfort may depend on all of the joint torques.
Sources: Berret et al., *The inactivation principle* (2008), Theorem 2, Eqs. (7), (17), (20),
https://doi.org/10.1371/journal.pcbi.1000194; stated along a Hamiltonian-maximizing arc. -/
theorem exists_inactive_joint_interval {n : ℕ} {a b p₀ : ℝ} {lo hi : J[n]}
    {ω p q u : ℝ → J[n]} {A : ℝ → J[n] → J[n]} {g : ℝ → J[n] → ℝ} {ψ : ℝ → ℝ}
    (i : Fin n) (hab : a < b) (hp : 0 < p₀) (hz : 0 ∈ Icc (lo i) (hi i))
    (hu : ∀ t ∈ Icc a b, u t ∈ Icc lo hi)
    (hm : ∀ t ∈ Icc a b, IsMaxOn (hamiltonian p₀ (ω t) (p t) (q t) (A t) (g t)) (Icc lo hi) (u t))
    (hd : ∀ t ∈ Icc a b, HasDerivAt (fun v => smoothPart p₀ (ω t) (p t) (q t) (A t) (g t)
      (Function.update (u t) i v)) (ψ t) (u t i))
    (hψ : ContinuousOn ψ (Icc a b)) (hω : ContinuousOn (fun t => ω t i) (Icc a b))
    (hn : ∀ t ∈ Icc a b, ω t i ≠ 0) (hs : u a i * u b i < 0) :
    ∃ l r : ℝ, a < l ∧ l < r ∧ r < b ∧ ∀ t ∈ Icc l r, u t i = 0 :=
  exists_inactive_interval hab hp hz (fun t ht => ⟨(hu t ht).1 i, (hu t ht).2 i⟩) hd
    (fun t ht => isMaxOn_joint (hu t ht) (hm t ht) i) hψ hω hn hs

/-- Hold the velocity `ω`, torque `u` and costates `p,q` fixed, and vary one position
coordinate `s`. If each acceleration `A(s,u)ⱼ` and the comfort cost `g(s,u)` have
derivatives `A'ⱼ` and `g'` at `s₀`, the position adjoint right-hand side `-∂H/∂s`
is `p₀ g' - ∑ⱼ qⱼ A'ⱼ` there. No velocity sign restriction is needed.
Sources: Berret et al., *The inactivation principle* (2008), Eqs. (6), (7), (17),
https://doi.org/10.1371/journal.pcbi.1000194; expanded coordinate identity. -/
theorem position_adjoint {n : ℕ} {p₀ s₀ dg : ℝ} {ω p q u dA : J[n]}
    {A : ℝ → J[n] → J[n]} {g : ℝ → J[n] → ℝ}
    (hA : ∀ j, HasDerivAt (fun s => A s u j) (dA j) s₀)
    (hg : HasDerivAt (fun s => g s u) dg s₀) :
    -(deriv (fun s => hamiltonian p₀ ω p q (A s) (g s) u) s₀) =
      p₀ * dg - ∑ j, q j * dA j := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    ((hA j).const_mul (q j)).const_add (p j * ω j)
  have hd : HasDerivAt (fun s => hamiltonian p₀ ω p q (A s) (g s) u)
      ((∑ j, q j * dA j) - p₀ * dg) s₀ :=
    (hsum.sub (hg.const_mul p₀)).sub_const (∑ j, p₀ * |ω j| * |u j|)
  rw [hd.deriv]; ring

/-- Fix torque `u` and costates `p,q`. Vary velocity coordinate `i` through its nonzero
value `ωᵢ`, holding the other velocities fixed. If `A(s,u)ⱼ` and `g(s,u)` have derivatives
`A'ⱼ` and `g'` there, the velocity adjoint right-hand side is
`-pᵢ - ∑ⱼ qⱼ A'ⱼ + p₀ (g' + sign(ωᵢ) |uᵢ|)`. No derivative at the speed kink is asserted.
Sources: Berret et al., *The inactivation principle* (2008), Eqs. (6), (7), (17),
https://doi.org/10.1371/journal.pcbi.1000194; expanded coordinate identity. -/
theorem velocity_adjoint {n : ℕ} {p₀ dg : ℝ} {ω p q u dA : J[n]}
    {A : ℝ → J[n] → J[n]} {g : ℝ → J[n] → ℝ}
    (i : Fin n) (hw : ω i ≠ 0) (hA : ∀ j, HasDerivAt (fun s => A s u j) (dA j) (ω i))
    (hg : HasDerivAt (fun s => g s u) dg (ω i)) :
    -(deriv (fun s => hamiltonian p₀ (Function.update ω i s) p q (A s) (g s) u) (ω i)) =
      -p i - (∑ j, q j * dA j) + p₀ * (dg + (SignType.sign (ω i) : ℝ) * |u i|) := by
  let B := ∑ j ∈ Finset.univ.erase i, p j * ω j
  let C := ∑ j ∈ Finset.univ.erase i, p₀ * |ω j| * |u j|
  have hform (s : ℝ) : hamiltonian p₀ (Function.update ω i s) p q (A s) (g s) u =
      B + p i * s + (∑ j, q j * A s u j) - p₀ * g s u - (C + p₀ * |s| * |u i|) := by
    simp only [hamiltonian, smoothPart, Finset.sum_add_distrib]
    rw [sum_update_coord (fun j z => p j * z), sum_update_coord (fun j z => p₀ * |z| * |u j|)]
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hA j).const_mul (q j)
  have hb := (hasDerivAt_const_mul (x := ω i) (p i)).const_add B
  have hc := (((hasDerivAt_abs hw).const_mul p₀).mul_const |u i|).const_add C
  have h : deriv (fun s => B + p i * s + (∑ j, q j * A s u j) - p₀ * g s u -
      (C + p₀ * |s| * |u i|)) (ω i) =
      p i + (∑ j, q j * dA j) - p₀ * dg - p₀ * (SignType.sign (ω i) : ℝ) * |u i| :=
    (((hb.add hsum).sub (hg.const_mul p₀)).sub hc).deriv
  simp_rw [hform]
  rw [h]; ring

end AbsoluteWorkControl

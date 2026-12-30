/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.NConnectedPair
public import MathlibExt.Topology.Homotopy.SerreFibration
import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Relative connectivity of preimages under fibrations

Relative disk representatives keep a marked boundary point fixed. An arbitrary lift of a
stationary track need not be stationary. A continuous parameter clock lets us fix the
lift on its zero set without any path-lift uniqueness assumption.

## References

* A. Hatcher, *Algebraic Topology*, author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Lemma 4D.2,
  p. 433, and the disk description of relative homotopy and connectivity, pp. 343, 346.
  Page numbers here are those of that edition.
-/

public noncomputable section
open Set Topology Filter ContinuousMap Metric Function
open scoped unitInterval
namespace ContinuousMap.IsSerreFibration
variable {B E : Type*} [TopologicalSpace B] [TopologicalSpace E] {p : C(E, B)}
local notation "Disk" k => Subtype (Membership.mem (closedBall (0 : EuclideanSpace ℝ (Fin k)) 1))
local notation "Rim" k => (Set.ofPred fun z : Disk k ↦ ‖Subtype.val z‖ = 1)

private def clip (s : ℝ) : I := projIcc 0 1 zero_le_one s
private theorem clip_val (t : I) : clip t.val = t := projIcc_val zero_le_one t

-- Changing the time parameter arbitrarily is continuous at a stationary track provided
-- the family is continuous. Compactness of the time interval makes the neighborhood uniform.
private theorem stationaryAt {X : Type*} [TopologicalSpace X] (H : C(I × X, B)) (e : I × X → I)
    (z : I × X) (h : ∀ t, H (t, z.2) = H (0, z.2)) :
    ContinuousAt (fun w ↦ H (e w, w.2)) z := by
  apply continuousAt_def.mpr; intro s hs
  obtain ⟨o, hso, ho, hin⟩ := mem_nhds_iff.mp hs
  have tube : (univ : Set I) ×ˢ {z.2} ⊆ H ⁻¹' o := by
    rintro ⟨t, x⟩ ⟨_, rfl⟩; change H (t, z.2) ∈ o; rw [h]; simpa only [h] using hin
  obtain ⟨u, v, _, hv, hu, hv', hsub⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (ho.preimage H.continuous) tube
  have nb : v ∈ 𝓝 z.2 := hv.mem_nhds (hv' (mem_singleton _))
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds nb] with w hw
  exact hso (hsub ⟨hu (mem_univ _), hw⟩ : H (e w, w.2) ∈ o)

private theorem lifts_disk (hp : p.IsSerreFibration) {n : ℕ} (g : C(Disk n, E))
    (H : C(I × Disk n, B))
    (hg : ∀ x, H (0, x) = p (g x)) : ∃ L : C(I × Disk n, E),
      (∀ x, L (0, x) = g x) ∧ ∀ z, p (L z) = H z := by
  let down : C(TopCat.disk.{0} n, Disk n) := ⟨ULift.down, continuous_uliftDown⟩
  let up : C(Disk n, TopCat.disk.{0} n) := ⟨ULift.up, continuous_uliftUp⟩
  obtain ⟨K, hK, hpK⟩ :=
    hp n (g.comp down) (H.comp ((ContinuousMap.id I).prodMap down)) (fun x ↦ hg _)
  exact ⟨K.comp ((ContinuousMap.id I).prodMap up), fun x ↦ hK (up x), fun z ↦ hpK _⟩

/-- **A lift of a disk homotopy can be fixed on a prescribed zero set.** Let $p:E\to B$
be a Serre fibration, let $g:D^n\to E$ lift the initial map of a homotopy $H$, and let
$d:D^n\to[0,1]$ be continuous. If every base track on $d^{-1}(0)$ is stationary, there
is a lift of $H$ starting at $g$ and stationary on that same zero set. The input lifting
property need not supply unique or stationary lifts.

Source: This zero-set lifting statement is derived here for the disk-lifting step of
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
online edition, proof of Lemma 4D.2, p. 433, which treats fiber bundles. -/
theorem exists_lift_fixed_zero (hp : p.IsSerreFibration) {n : ℕ} (d : C(Disk n, I))
    (g : C(Disk n, E)) (H : C(I × Disk n, B)) (h₀ : ∀ x, H (0, x) = p (g x))
    (hs : ∀ x, d x = 0 → ∀ t, H (t, x) = H (0, x)) :
    ∃ L : C(I × Disk n, E), (∀ x, L (0, x) = g x) ∧ (∀ z, p (L z) = H z) ∧
      ∀ x, d x = 0 → ∀ t, L (t, x) = g x := by
  let clock (z : I × Disk n) := clip (z.1.val / (d z.2).val)
  let run : C(I × Disk n, B) := ⟨fun z ↦ H (clock z, z.2), by
    apply continuous_iff_continuousAt.mpr; intro z; by_cases hz : d z.2 = 0
    · exact stationaryAt H clock z (hs _ hz)
    · apply H.continuous.continuousAt.comp (f := fun w ↦ (clock w, w.2))
      apply ContinuousAt.prodMk _ continuous_snd.continuousAt
      apply continuous_projIcc.continuousAt.comp
      exact (continuous_subtype_val.comp continuous_fst).continuousAt.div
        ((continuous_subtype_val.comp (d.continuous.comp continuous_snd)).continuousAt)
        (unitInterval.coe_ne_zero.mpr hz)⟩
  have ci (x : Disk n) : clock (0, x) = 0 := by
    change clip (0 / _) = 0; rw [zero_div]; exact clip_val 0
  obtain ⟨K, hK, pK⟩ := lifts_disk hp g run (fun x ↦ by change H (clock (0, x), x) = _; rw [ci, h₀])
  let sample : C(I × Disk n, I × Disk n) := ⟨fun z ↦ (z.1 * d z.2, z.2),
    (continuous_fst.mul (d.continuous.comp continuous_snd)).prodMk continuous_snd⟩
  refine ⟨K.comp sample, fun x ↦ ?_, fun z ↦ ?_, fun x hx t ↦ ?_⟩
  · change K (0 * d x, x) = _; rw [zero_mul, hK]
  · change p (K (sample z)) = _; rw [pK]; change H (clock (sample z), z.2) = H z
    by_cases hx : d z.2 = 0
    · exact (hs _ hx _).trans (hs _ hx z.1).symm
    · have ce : clock (sample z) = z.1 := by
        change clip ((z.1.val * (d z.2).val) / (d z.2).val) = z.1
        rw [mul_div_cancel_right₀ _ (unitInterval.coe_ne_zero.mpr hx), clip_val]
      rw [ce]
  · change K (t * d x, x) = g x; rw [hx, mul_zero, hK]

private def segment {n : ℕ} (y : Disk n) : C(I × Disk n, Disk n) := by
  let go (z : I × Disk n) := AffineMap.lineMap z.2.val y.val z.1.val
  have hg : Continuous go := by dsimp [go, AffineMap.lineMap_apply_module]; fun_prop
  exact ⟨fun z ↦ ⟨go z, (convex_closedBall _ _).lineMap_mem z.2.2 y.2 z.1.2⟩, hg.subtype_mk _⟩
private theorem segment_zero {n : ℕ} (y z : Disk n) : segment y (0, z) = z := by
  apply Subtype.ext; simp [segment]
private theorem segment_one {n : ℕ} (y z : Disk n) : segment y (1, z) = y := by
  apply Subtype.ext; simp [segment]
private theorem segment_fix {n : ℕ} (y : Disk n) (t : I) : segment y (t, y) = y := by
  apply Subtype.ext; simp [segment]

/-- **Disk lifting relative to a closed set of stationary parameters.** Given a Serre
fibration, a disk homotopy and an initial lift, suppose the base homotopy is stationary
at every point of a closed subset of the parameter disk. Its lift may be chosen to stay
at its initial values on the whole closed subset. The subset may be empty or the entire
disk; this is not a claim of uniqueness of path lifts.

Source: This relative statement for closed stationary sets is derived here from the disk
lifting setting of A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, proof of Lemma 4D.2, p. 433, for fiber bundles. -/
theorem exists_lift_fixed_closed (hp : p.IsSerreFibration) {n : ℕ} {S : Set (Disk n)}
    (hS : IsClosed S) (g : C(Disk n, E)) (H : C(I × Disk n, B)) (h₀ : ∀ x, H (0, x) = p (g x))
    (hs : ∀ x ∈ S, ∀ t, H (t, x) = H (0, x)) :
    ∃ L : C(I × Disk n, E), (∀ x, L (0, x) = g x) ∧ (∀ z, p (L z) = H z) ∧
      ∀ x ∈ S, ∀ t, L (t, x) = g x := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨L, hi, hl⟩ := lifts_disk hp g H h₀; exact ⟨L, hi, hl, by simp⟩
  let d : C(Disk n, I) := ⟨fun x ↦ ⟨min 1 (infDist x S), le_min zero_le_one infDist_nonneg,
    min_le_left ..⟩, (continuous_const.min (continuous_infDist_pt S)).subtype_mk _⟩
  have eq (x) : d x = 0 ↔ x ∈ S := by
    rw [hS.mem_iff_infDist_zero hne]; constructor
    · intro he; have h := congrArg Subtype.val he; change min (1 : ℝ) (infDist x S) = 0 at h
      by_contra hn; exact (lt_min (by norm_num) (lt_of_le_of_ne infDist_nonneg (Ne.symm hn))).ne' h
    · intro he; apply Subtype.ext; change min (1 : ℝ) (infDist x S) = 0
      rw [he, min_eq_right zero_le_one]
  obtain ⟨L, hi, hl, hf⟩ := hp.exists_lift_fixed_zero d g H h₀ (fun x hx ↦ hs x ((eq x).mp hx))
  exact ⟨L, hi, hl, fun x hx ↦ hf x ((eq x).mpr hx)⟩

/-- **A lifted relative disk is null exactly when its projection is null.** Let $p:E\to B$
be a Serre fibration, $A$ a subset of $B$, and $f:D^m\to E$ a map taking the boundary
into $p^{-1}(A)$, with marked boundary point $s$. Then $f$ is homotopic to the constant
at $f(s)$ through maps of this pair fixing $s$ if and only if $pf$ is null in the same
sense for $(B,A)$ at $pf(s)$. No surjectivity or connectivity hypothesis is needed.

Source: This representative criterion is derived here from the lifting argument for fiber
bundles in A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Lemma 4D.2, p. 433; for relative disks see §4.1, p. 343. -/
theorem relativeDisk_null_iff (hp : p.IsSerreFibration) {A : Set B} {m : ℕ} (s : Rim m)
    (f : C(Disk m, E)) (hf : MapsTo f (Rim m) (p ⁻¹' A)) :
    f.HomotopicWith (.const _ (f s)) (fun g ↦ MapsTo g (Rim m) (p ⁻¹' A) ∧ g s = f s) ↔
    (p.comp f).HomotopicWith (.const _ (p (f s))) (fun g ↦ MapsTo g (Rim m) A ∧ g s = p (f s)) := by
  constructor
  · rintro ⟨H⟩
    exact ⟨{ toContinuousMap := p.comp H.toContinuousMap
             map_zero_left := fun z ↦ congrArg p (H.apply_zero z)
             map_one_left := fun z ↦ congrArg p (H.apply_one z)
             prop' := fun t ↦ ⟨fun z hz ↦ (H.prop t).1 hz, congrArg p (H.prop t).2⟩ }⟩
  · rintro ⟨H⟩
    have stationary (x : Disk m) (hx : x ∈ ({s.val} : Set (Disk m))) (t : I) :
        H (t, x) = H (0, x) := by
      obtain rfl : x = s.val := hx
      exact ((H.prop t).2).trans (H.apply_zero _).symm
    obtain ⟨L, hL, pL, hold⟩ := hp.exists_lift_fixed_closed isClosed_singleton f H.toContinuousMap
      (H.apply_zero) stationary
    let g : C(Disk m, E) := L.comp ((ContinuousMap.const _ (1 : I)).prodMk (.id _))
    have inA (x : Disk m) : g x ∈ p ⁻¹' A := by
      change p (L (1, x)) ∈ A; rw [pL]; change H (1, x) ∈ A; rw [H.apply_one]; exact hf s.2
    have same (t : I) : L (t, s.val) = f s.val := hold s.val (mem_singleton _) t
    apply HomotopicWith.trans (g := g)
    · refine ⟨⟨⟨L, hL, fun _ ↦ rfl⟩, fun t ↦ ⟨?_, same t⟩⟩⟩
      intro z hz; change p (L (t, z)) ∈ A; rw [pL]; exact (H.prop t).1 hz
    · refine ⟨{ toContinuousMap := g.comp (segment s.val)
                map_zero_left := fun z ↦ congrArg g (segment_zero _ _)
                map_one_left := fun z ↦ (congrArg g (segment_one _ _)).trans (same 1)
                prop' := fun t ↦ ⟨fun z _ ↦ inA _, (congrArg g (segment_fix _ t)).trans (same 1)⟩ }⟩

/-- **Relative connectivity passes to inverse images under a Serre fibration.** If
$p:E\to B$ has disk homotopy lifting and $(B,A)$ is $n$-connected, then
$(E,p^{-1}(A))$ is $n$-connected.
The conclusion includes meeting every path component in degree zero and nullhomotopies
of relative disks fixing the chosen boundary point in positive degree. No surjectivity
of $p$ or openness or closedness of $A$ is required.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Lemma 4D.2, p. 433, for fiber bundles. The formulation for any
Serre fibration and the fixed-point lifting argument are derived here. -/
theorem isNConnectedPair_preimage (hp : p.IsSerreFibration) {A : Set B} {n : ℕ}
    (h : IsNConnectedPair n A) : IsNConnectedPair n (p ⁻¹' A) := by
  constructor
  · intro y; obtain ⟨a, ⟨γ⟩⟩ := h.1 (p y)
    obtain ⟨L, h₀, hL⟩ := hp.exists_path_lift γ.symm y γ.symm.source
    have e : p (L 1) = a.val := (hL 1).trans γ.symm.target
    exact ⟨⟨L 1, show p (L 1) ∈ A from e.symm ▸ a.2⟩, Joined.symm ⟨⟨L, h₀, rfl⟩⟩⟩
  · intro k hk s f hf
    exact (hp.relativeDisk_null_iff s f hf).mpr (h.2 k hk s (p.comp f) hf)

/-- **A disk map into the base lifts from any point over a chosen disk value.** For a
Serre fibration $p:E\to B$, a map from a closed disk to $B$, and a chosen point upstairs
over its value at $s$, there is a lift of the entire disk map taking that prescribed
value at $s$. The point $s$ may be on the boundary or in the interior, and the disk may
have dimension zero.

Source: This marked lift is derived here from the disk lifting used in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, proof of Lemma 4D.2, p. 433, for fiber bundles. -/
theorem exists_diskLift (hp : p.IsSerreFibration) {k : ℕ} (f : C(Disk k, B)) (s : Disk k)
    (y : E) (hy : p y = f s) : ∃ g : C(Disk k, E), g s = y ∧ ∀ z, p (g z) = f z := by
  let rev : C(I, I) := ⟨unitInterval.symm, unitInterval.continuous_symm⟩
  let H : C(I × Disk k, B) := f.comp ((segment s).comp (rev.prodMap (.id _)))
  have h₀ (z : Disk k) : H (0, z) = p y := by
    change f (segment s (unitInterval.symm 0, z)) = _; simp [segment_one, hy]
  obtain ⟨L, hi, hl, hold⟩ := hp.exists_lift_fixed_closed (S := {s})
    isClosed_singleton (.const _ y) H h₀ (by
    intro x hx t; have ex : x = s := hx; subst x
    change f (segment s (unitInterval.symm t, s)) = f (segment s (unitInterval.symm 0, s))
    rw [segment_fix, segment_fix])
  refine ⟨L.comp ((ContinuousMap.const _ (1 : I)).prodMk (.id _)),
    hold s (mem_singleton _) 1, fun z ↦ ?_⟩
  change p (L (1, z)) = f z; rw [hl]
  change f (segment s (unitInterval.symm 1, z)) = _; simp [segment_zero]

/-- **Surjective Serre fibrations detect relative connectivity by inverse image.** For
any subset $A$ of the base of a surjective Serre fibration $p:E\to B$, the pair $(B,A)$
is $n$-connected if and only if $(E,p^{-1}(A))$ is $n$-connected. The subspaces carry
their actual subspace topologies, and the assertion includes $n=0$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Lemma 4D.2, p. 433, for the forward implication for fiber bundles.
The converse and the Serre-fibration formulation are derived here. -/
theorem isNConnectedPair_preimage_iff (hp : p.IsSerreFibration) (hsur : Surjective p)
    (n : ℕ) (A : Set B) : IsNConnectedPair n (p ⁻¹' A) ↔ IsNConnectedPair n A := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, hp.isNConnectedPair_preimage⟩
  · intro b; obtain ⟨y, rfl⟩ := hsur b; obtain ⟨a, ⟨γ⟩⟩ := h.1 y
    exact ⟨⟨p a.val, a.2⟩, ⟨γ.map p.continuous⟩⟩
  · intro k hk s f hf; obtain ⟨y, hy⟩ := hsur (f s.val)
    obtain ⟨g, hg, hpG⟩ := hp.exists_diskLift f s.val y hy
    obtain ⟨H⟩ := h.2 k hk s g (fun z hz ↦ by change p (g z) ∈ A; rw [hpG]; exact hf hz)
    refine ⟨{ toContinuousMap := p.comp H.toContinuousMap
              map_zero_left := fun z ↦ (congrArg p (H.apply_zero z)).trans (hpG z)
              map_one_left := fun z ↦ (congrArg p (H.apply_one z)).trans (hpG s.val)
              prop' := fun t ↦
                ⟨fun z hz ↦ (H.prop t).1 hz, (congrArg p (H.prop t).2).trans (hpG _)⟩ }⟩

/-- **A Serre fibration detects connectivity on the part of the base it reaches.**
For any Serre fibration $p:E\to B$ and subset $A$ of $B$, the pair $(E,p^{-1}(A))$
is $n$-connected exactly when the image of $p$, with its subspace topology, is
$n$-connected relative to its intersection with $A$. Surjectivity onto $B$ is not needed.

Source: This image-relative characterization is derived here from the inverse-image
question in A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Lemma 4D.2, p. 433, whose assertion is the forward transfer for
fiber bundles. -/
theorem isNConnectedPair_preimage_iff_range (hp : p.IsSerreFibration) (n : ℕ) (A : Set B) :
    IsNConnectedPair n (p ⁻¹' A) ↔ IsNConnectedPair n ((Subtype.val : range p → B) ⁻¹' A) := by
  let q : C(E, range p) := ⟨rangeFactorization p, p.continuous.rangeFactorization⟩
  have hq : q.IsSerreFibration := by
    intro k g H hi
    obtain ⟨L, hL, pl⟩ := hp k g ((ContinuousMap.subtypeVal _).comp H)
      (fun x ↦ congrArg Subtype.val (hi x))
    exact ⟨L, hL, fun z ↦ Subtype.ext (pl z)⟩
  exact hq.isNConnectedPair_preimage_iff (fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩) n
    ((Subtype.val : range p → B) ⁻¹' A)

end ContinuousMap.IsSerreFibration

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Body
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic

/-!
# The closed-body lattice point count

Average the number of points of a half-body in a lattice coset. The differences of the points
in one large fiber lie in the original body; the torsion-free sumset inequality counts them.
To include integral volume thresholds, dilate the compact body without adding lattice points.
-/

namespace MetaMathlibExt
open MeasureTheory Set Module Filter Bornology
open scoped Pointwise Topology ENNReal
noncomputable section
private abbrev E (n : ℕ) := Fin n → ℝ
private abbrev basisZ (n : ℕ) := Pi.basisFun ℝ (Fin n)
private abbrev L (n : ℕ) := (Submodule.span ℤ (range (basisZ n))).toAddSubgroup
private abbrev pts {n : ℕ} (K : Set (E n)) := {z : L n | (z : E n) ∈ K}
private lemma finitePts {n : ℕ} {K : Set (E n)} (h : IsBounded K) : (pts K).Finite := by
  exact ((ZSpan.setFinite_inter (basisZ n) h).preimage Subtype.val_injective.injOn).subset
    fun z hz ↦ ⟨hz,z.2⟩
private lemma fundVol (n : ℕ) : volume (ZSpan.fundamentalDomain (basisZ n))=1 := by
  rw [ZSpan.fundamentalDomain_pi_basisFun,volume_pi_pi]; simp [Real.volume_Ico]
private lemma countZ (n : ℕ) : Countable (L n) := by
  apply Set.Countable.to_subtype
  apply (Set.countable_range (fun z : Fin n → ℤ ↦ (fun i ↦ (z i:ℝ)))).mono
  intro x hx; choose k hk using ((basisZ n).mem_span_iff_repr_mem ℤ _).mp hx; exact ⟨k,funext hk⟩
private lemma many {n m : ℕ} (K : ConvexBody (E n)) (sym : ∀ x ∈ K, -x ∈ K)
    (large : (m : ℝ≥0∞) * 2 ^ n < volume (K : Set (E n))) :
    2*m+1 ≤ (pts (K : Set (E n))).ncard := by
  classical
  let cnt := countZ n
  let F := ZSpan.fundamentalDomain (basisZ n)
  let S := (2⁻¹ : ℝ) • (K : Set (E n))
  have sc : IsCompact S := K.isCompact.smul _
  let func (z : L n) (x : E n) : ℝ≥0∞ := S.indicator (fun _ ↦ 1) ((z:E n)+x)
  have mg (z : L n) : Measurable (func z) :=
    (measurable_const.indicator sc.measurableSet).comp (measurable_const_add _)
  have vol : (m : ℝ≥0∞)<volume S := by
    change _ < volume ((2⁻¹ : ℝ) • (K:Set (E n)))
    rw [Measure.addHaar_smul_of_nonneg volume (by norm_num : (0:ℝ) ≤ 2⁻¹)]
    simp only [Module.finrank_pi,Fintype.card_fin, inv_pow]
    rw [ENNReal.ofReal_inv_of_pos (pow_pos (by norm_num : (0:ℝ)<2) _),
      ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_ofNat,←ENNReal.div_eq_inv_mul]
    exact (ENNReal.lt_div_iff_mul_lt (Or.inl (by positivity)) (Or.inl (by finiteness))).mpr large
  have total : volume S=∫⁻ x in F, ∑' z : L n, func z x := by
    rw [lintegral_tsum (fun z ↦ (mg z).aemeasurable)]
    simpa [func,AddSubgroup.vadd_def,sc.measurableSet] using
      (ZSpan.isAddFundamentalDomain' (basisZ n) volume).lintegral_eq_tsum''
        (S.indicator (fun _ ↦ 1))
  obtain ⟨x,hx⟩ : ∃ x, (m:ℝ≥0∞)<∑' z : L n, func z x := by
    by_contra! h; apply vol.not_ge; rw [total]
    exact (lintegral_mono (fun x ↦ h x)).trans (by
      rw [lintegral_const,Measure.restrict_apply_univ,fundVol,mul_one])
  let T : Set (L n) := {z | (z:E n)+x∈S}
  have ft : T.Finite := (finitePts (K := (fun y ↦ y+x) ⁻¹' S) (by
    have eq : (fun y ↦ y+x) ⁻¹' S = (fun y ↦ y-x) '' S := by
      ext y; constructor
      · intro h; exact ⟨y+x,h,add_sub_cancel_right ..⟩
      · rintro ⟨w,hw,rfl⟩; simpa using hw
    rw [eq]; exact (sc.image (by fun_prop)).isBounded))
  let t := ft.toFinset
  have hsize : m<t.card := by
    have eq : (∑' z : L n, func z x)=(t.card : ℝ≥0∞) := by
      rw [tsum_eq_sum (s:=t) (fun z hz ↦ Set.indicator_of_notMem
        (show (z:E n)+x∉S from fun h ↦ hz (ft.mem_toFinset.mpr h)) _)]
      calc _ = ∑ _z ∈ t, (1:ℝ≥0∞) := Finset.sum_congr rfl (fun z hz ↦
           Set.indicator_of_mem (s:=S) (ft.mem_toFinset.mp hz) _)
           _ = _ := by simp
    rw [eq] at hx; exact_mod_cast hx
  have hne : t.Nonempty := Finset.card_pos.mp (by omega)
  have H := cauchy_davenport_of_isAddTorsionFree hne (s:=t) (t := -t) (by simpa)
  have sub : ↑(t+ -t) ⊆ pts (K:Set (E n)) := by
    intro z hz; obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hz
    have hnb : -b∈t := by simpa using hb
    obtain ⟨v,hv,ev⟩ := ft.mem_toFinset.mp ha
    obtain ⟨w,hw,ew⟩ := ft.mem_toFinset.mp hnb
    have eq : (a:E n)+b=(2⁻¹:ℝ) • v+(2⁻¹:ℝ) • (-w) := by
      change (2⁻¹:ℝ) • v=(a:E n)+x at ev
      change (2⁻¹:ℝ) • w=(-(b:E n))+x at ew
      rw [smul_neg,ev,ew]; abel
    change (a:E n)+b ∈ K; rw [eq]
    exact K.convex hv (sym _ hw) (by norm_num) (by norm_num) (by norm_num)
  have bound := Set.ncard_le_ncard sub (finitePts K.isBounded)
  simp only [Set.ncard_coe_finset] at bound; simp only [Finset.card_neg] at H; omega

/-- **A closed symmetric convex body contains the van der Corput number of lattice points.**
If $n\ge1$ and $\Omega\subset\mathbb R^n$ is a closed, bounded, centrally symmetric convex
body, then $\#(\Omega\cap\mathbb Z^n)\ge2\lfloor\operatorname{Vol}(\Omega)/2^n\rfloor+1$.

Source: Pete L. Clark, *Geometry of Numbers with Applications to Number Theory*, §5.8,
Theorem 5.11(b), p. 31, proof assigned as an exercise on p. 32, whose hint says the earlier
proofs generalize; the averaging follows the proof of Theorem 5.10 (pp. 30–31) and the passage
to the volume threshold the proof of Corollary 5.2 (p. 27) (not read; unverified). -/
public theorem symmetric_convex_lattice_count_ge_van_der_corput_floor_bound
    {n : ℕ} (hn : 0 < n) (K : ConvexBody (Fin n → ℝ)) (sym : ∀ x ∈ K, -x ∈ K) :
    2 * ⌊volume.real (K : Set (Fin n → ℝ)) / 2 ^ n⌋₊ + 1 ≤
      Set.ncard {z : Fin n → ℤ | (fun i ↦ (z i : ℝ)) ∈ K} := by
  classical
  let L' := L n
  have cz := countZ n
  have zn := K.zero_mem_of_symmetric sym
  let m := ⌊volume.real (K : Set (E n)) / 2^n⌋₊
  let ptsK := pts (K : Set (E n))
  have card : ptsK.ncard = Set.ncard {z : Fin n → ℤ | (fun i ↦ (z i:ℝ))∈K} := by
    symm; apply Set.ncard_congr (fun z hz ↦ (⟨fun i ↦ (z i:ℝ),
      ((basisZ n).mem_span_iff_repr_mem ℤ _).mpr (fun i ↦ ⟨z i,rfl⟩)⟩ : L n))
      (fun _ hz ↦ hz) (fun _ _ _ _ h ↦ by simpa [Subtype.ext_iff,funext_iff] using h)
    intro z hz; choose k hk using ((basisZ n).mem_span_iff_repr_mem ℤ _).mp z.prop
    exact ⟨k,by simpa [show (fun i ↦ (k i:ℝ))=(z:E n) from funext hk,ptsK,pts] using hz,
      Subtype.ext (funext hk)⟩
  change 2*m+1 ≤ _; rw [←card]
  have volne := K.isCompact.measure_lt_top (μ:=volume)
  have mvol : (m:ℝ)*2^n ≤ volume.real (K : Set (E n)) :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  by_cases mz : m=0
  · have hh := (Set.ncard_pos (finitePts K.isBounded)).mpr (show ptsK.Nonempty from ⟨0,zn⟩)
    rw [mz]; change 1 ≤ ptsK.ncard; exact hh
  have mpos : 0<m := Nat.pos_of_ne_zero mz
  have mv : (m:ℝ≥0∞)*2^n ≤ volume (K:Set (E n)) := by
    apply (ENNReal.toReal_le_toReal (by finiteness) volne.ne).mp; simpa [measureReal_def] using mvol
  by_cases m1 : m=1
  · have nonemptyI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    obtain ⟨z,nz,hz⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
      (ZSpan.isAddFundamentalDomain' (basisZ n) volume) sym K.convex K.isCompact (by
        rw [fundVol,one_mul]
        simpa only [m1,Nat.cast_one,one_mul,Module.finrank_pi,Fintype.card_fin] using mv)
    have sub : ({0,z,-z}:Finset (L n)) ⊆ (finitePts K.isBounded).toFinset := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl|rfl|rfl
      · exact (finitePts K.isBounded).mem_toFinset.mpr zn
      · exact (finitePts K.isBounded).mem_toFinset.mpr hz
      · exact (finitePts K.isBounded).mem_toFinset.mpr (sym _ hz)
    have h := Finset.card_le_card sub
    have nz' : z ≠ -z := by
      intro e; apply nz; apply Subtype.ext; funext i
      have H := congrArg (fun w : L n ↦ (w:E n) i) e
      change (z:E n) i = -(z:E n) i at H; change (z:E n) i=0; linarith
    rw [Set.ncard_eq_toFinset_card ptsK (finitePts K.isBounded)]
    simpa [m1,nz,nz.symm,nz',ptsK] using h
  have extBody : ∀ᶠ c in 𝓝[>] (1:ℝ), (pts (c • (K : Set (E n)))) ⊆ ptsK := by
    let T := pts ((2:ℝ) • (K : Set (E n)))
    have ft : T.Finite := finitePts (K.isCompact.smul (2:ℝ)).isBounded
    have small (z : L n) (_hz : z∈T) : ∀ᶠ c in 𝓝[>] (1:ℝ), z∈pts (c • (K:Set (E n))) → z∈ptsK := by
      by_cases hk : z∈ptsK
      · exact .of_forall fun _ _ ↦ hk
      · have cont : ContinuousAt (fun c : ℝ ↦ c⁻¹ • (z:E n)) 1 := by fun_prop (disch := norm_num)
        have off := ((cont.continuousWithinAt (s:=Ioi (1:ℝ))).preimage_mem_nhdsWithin
          (K.isClosed.isOpen_compl.mem_nhds (by simpa [ptsK,pts] using hk)))
        filter_upwards [off,self_mem_nhdsWithin (s:=Ioi (1:ℝ))] with c hc gt
        rintro ⟨y,hy,e⟩; change c • y=(z:E n) at e; change 1<c at gt
        apply (hc ?_).elim; change c⁻¹ • (z:E n) ∈ K
        rw [←e,inv_smul_smul₀ (by linarith : c≠0)]; exact hy
    filter_upwards [(Filter.eventually_all_finite ft).mpr small,self_mem_nhdsWithin (s:=Ioi (1:ℝ)),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (1:ℝ)<2))] with c H low high
    change 1<c at low; change c<2 at high
    intro z hz; apply H z _ hz
    obtain ⟨y,hy,ey⟩ := hz
    refine ⟨(c/2) • y,?_,?_⟩
    · simpa using K.convex zn hy (a:=1-c/2) (b:=c/2) (by linarith) (by linarith) (by ring)
    · change (2:ℝ) • ((c/2) • y)=(z:E n); rw [smul_smul,show 2*(c/2)=c by ring]; exact ey
  obtain ⟨c,sub,hc⟩ := (extBody.and (show ∀ᶠ c in 𝓝[>] (1:ℝ), 1<c from self_mem_nhdsWithin)).exists
  let K' : ConvexBody (E n) :=
    ⟨c • (K:Set (E n)),K.convex.smul _,K.isCompact.smul _,K.nonempty.image _⟩
  have sy' : ∀ v ∈ K', -v∈K' := by rintro _ ⟨v,hv,rfl⟩; exact ⟨-v,sym _ hv,smul_neg ..⟩
  apply (many K' sy' ?_).trans (Set.ncard_le_ncard sub (finitePts K.isBounded))
  change _ < volume (c • (K:Set (E n)))
  rw [Measure.addHaar_smul_of_nonneg volume (by linarith : 0≤c)]
  simp only [Module.finrank_pi,Fintype.card_fin]
  have pos : volume (K : Set (E n)) ≠ 0 := ne_of_gt <| lt_of_lt_of_le (by positivity) mv
  apply mv.trans_lt; nth_rw 1 [←one_mul (volume (K : Set (E n)))]
  apply (ENNReal.mul_lt_mul_iff_left pos volne.ne).mpr
  exact ENNReal.one_lt_ofReal.mpr (one_lt_pow₀ hc hn.ne')

end
end MetaMathlibExt

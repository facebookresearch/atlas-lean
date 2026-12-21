/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Polytope.Faces
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.LeftRightNhds

/-!
# The Euler–Poincaré relation for convex polytopes

Slice a compact convex set and its relatively open convex cells by parallel hyperplanes.
A closed interval of heights has Euler weight one; an open interval has weight minus one.
Applying this observation to the relative interiors of the exposed faces gives the face sum.
-/

open Set Filter
open scoped Topology

namespace MathlibExt.Geometry.Polytope.FaceNumbersWanted

open Classical in
private noncomputable def mark (p : Prop) (a : ℤ) := if p then a else 0

/-- The difference between a value and its value immediately to the right. -/
private def Jump (f : ℝ → ℤ) (p : ℝ) (a : ℤ) :=
  ∀ x, ∀ᶠ y in 𝓝[>] x, f x - f y = mark (x = p) a

private theorem jump_closed {a b : ℝ} (hab : a ≤ b) (w : ℤ) :
    Jump (fun x => mark (x ∈ Icc a b) w) b w := by
  intro x
  filter_upwards [self_mem_nhdsWithin,
    (show ∀ᶠ y in 𝓝[>] x, x < a → y < a from by
      by_cases h : x < a
      · exact ((gt_mem_nhds h).filter_mono nhdsWithin_le_nhds).mono fun _ hy _ => hy
      · exact Eventually.of_forall fun _ hx => (h hx).elim),
    (show ∀ᶠ y in 𝓝[>] x, x < b → y < b from by
      by_cases h : x < b
      · exact ((gt_mem_nhds h).filter_mono nhdsWithin_le_nhds).mono fun _ hy _ => hy
      · exact Eventually.of_forall fun _ hx => (h hx).elim)] with y hxy ha hb
  change x < y at hxy
  simp only [mark, mem_Icc]
  split_ifs <;> grind

private theorem jump_open {a b : ℝ} (hab : a < b) (w : ℤ) :
    Jump (fun x => mark (x ∈ Ioo a b) w) a (-w) := by
  intro x
  have aux (z : ℝ) : ∀ᶠ y in 𝓝[>] x, x < z → y < z := by
    by_cases h : x < z
    · exact ((gt_mem_nhds h).filter_mono nhdsWithin_le_nhds).mono fun _ hy _ => hy
    · exact Eventually.of_forall fun _ hx => (h hx).elim
  filter_upwards [self_mem_nhdsWithin, aux a, aux b] with y hxy ha hb
  change x < y at hxy
  simp only [mark, mem_Ioo]
  split_ifs <;> grind

/-- Sum the right jumps at the finitely many contributing heights. -/
private theorem sum_jumps {ι : Type*} [Fintype ι] {f : ι → ℝ → ℤ} {p : ι → ℝ} {w : ι → ℤ}
    {g : ℝ → ℤ} {q : ℝ} {c : ℤ} (hf : ∀ i, Jump (f i) (p i) (w i)) (hg : Jump g q c)
    (h : ∀ x, ∑ i, f i x = g x) : ∑ i, w i = c := by
  classical
  have hc (x : ℝ) : ∑ i, mark (x = p i) (w i) = mark (x = q) c := by
    obtain ⟨y, hy, hy'⟩ := ((eventually_all.2 fun i => hf i x).and (hg x)).exists
    simp_rw [← hy]
    rw [Finset.sum_sub_distrib, h, h, hy']
  let T := insert q (Finset.univ.image p)
  have e := Finset.sum_congr (s₁ := T) (s₂ := T) rfl (fun x _ => hc x)
  rw [Finset.sum_comm] at e
  simpa [mark, T, Finset.sum_ite_eq'] using e

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A convex cell open along its direction space. Keeping the direction explicit means
that intersecting a cell with a level set needs no choice of new affine coordinates. -/
private structure Cell (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  carrier : Set E
  dir : Submodule ℝ E
  convex : Convex ℝ carrier
  sub_mem : ∀ {x y}, x ∈ carrier → y ∈ carrier → x - y ∈ dir
  along : ∀ {x}, x ∈ carrier → ∀ v ∈ dir, ∀ᶠ t : ℝ in 𝓝 0, t • v + x ∈ carrier

private noncomputable def Cell.cut (C : Cell E) (f : StrongDual ℝ E) (t : ℝ) : Cell E where
  carrier := C.carrier ∩ {x | f x = t}
  dir := C.dir ⊓ f.toLinearMap.ker
  convex := C.convex.inter (convex_hyperplane f.toLinearMap.isLinear t)
  sub_mem := by
    intro x y hx hy
    exact ⟨C.sub_mem hx.1 hy.1, by change f (x - y) = 0; rw [map_sub, hx.2, hy.2, sub_self]⟩
  along := by
    intro x hx v hv
    filter_upwards [C.along hx.1 v hv.1] with r hr
    refine ⟨hr, ?_⟩
    change f (r • v + x) = t
    rw [map_add, map_smul, show f v = 0 from hv.2, smul_zero, zero_add, hx.2]

private theorem cut_nonempty (C : Cell E) (f : StrongDual ℝ E) (t : ℝ) :
    (C.cut f t).carrier.Nonempty ↔ t ∈ f '' C.carrier := by
  exact ⟨fun ⟨x, hx, he⟩ => ⟨x, hx, he⟩, fun ⟨x, hx, he⟩ => ⟨x, hx, he⟩⟩

variable [FiniteDimensional ℝ E]

/-- Cutting a direction on which the height varies removes exactly one dimension. -/
private theorem codim_cut (V : Submodule ℝ E) (f : StrongDual ℝ E) (h : ¬ V ≤ f.toLinearMap.ker) :
    Module.finrank ℝ (V ⊓ f.toLinearMap.ker : Submodule ℝ E) + 1 = Module.finrank ℝ V := by
  obtain ⟨v, hv, hn⟩ := Set.not_subset.mp h
  change f v ≠ 0 at hn
  have hv₀ : v ≠ 0 := fun e => hn (by simp [e])
  let U := V ⊓ f.toLinearMap.ker
  have hl : U < V := lt_of_le_of_ne inf_le_left (fun e => h (e ▸ inf_le_right))
  have hs : V ≤ U ⊔ ℝ ∙ v := by
    intro x hx
    let c := f x / f v
    refine Submodule.mem_sup.mpr ⟨x - c • v, ⟨V.sub_mem hx (V.smul_mem _ hv), ?_⟩,
      c • v, Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton v)), sub_add_cancel _ _⟩
    change f (x - c • v) = 0
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hn, sub_self]
  have h₁ := Submodule.finrank_lt_finrank_of_lt hl
  have h₂ := Submodule.finrank_mono hs
  have h₃ := U.finrank_sup_add_finrank_inf_eq (ℝ ∙ v)
  rw [finrank_span_singleton hv₀] at h₃
  change Module.finrank ℝ U + 1 = _
  omega

private theorem cell_jump (C : Cell E) (f : StrongDual ℝ E) {K : Set E}
    (hk : IsCompact K) (hsub : C.carrier ⊆ K) :
    ∃ p, Jump (fun t => mark (C.cut f t).carrier.Nonempty
      ((-1 : ℤ) ^ Module.finrank ℝ (C.cut f t).dir))
      p (mark C.carrier.Nonempty ((-1 : ℤ) ^ Module.finrank ℝ C.dir)) := by
  classical
  let S := f '' C.carrier
  let w := (-1 : ℤ) ^ Module.finrank ℝ (C.dir ⊓ f.toLinearMap.ker : Submodule ℝ E)
  change ∃ p, Jump (fun t => mark (C.cut f t).carrier.Nonempty w) p _
  simp_rw [cut_nonempty]
  rcases C.carrier.eq_empty_or_nonempty with he | hc
  · exact ⟨0, by simp [he, Jump, mark]⟩
  rw [show mark C.carrier.Nonempty ((-1 : ℤ) ^ Module.finrank ℝ C.dir) =
      (-1 : ℤ) ^ Module.finrank ℝ C.dir by simp [mark, hc]]
  obtain ⟨a, ha⟩ := hc
  by_cases hz : C.dir ≤ f.toLinearMap.ker
  · have he : S = Icc (f a) (f a) := by
      rw [Icc_self]
      ext t
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact sub_eq_zero.mp ((map_sub f b a).symm.trans (hz (C.sub_mem hb ha)))
      · rintro rfl
        exact ⟨a, ha, rfl⟩
    refine ⟨f a, ?_⟩
    have hw : w = (-1 : ℤ) ^ Module.finrank ℝ C.dir :=
      congrArg (fun V : Submodule ℝ E => (-1 : ℤ) ^ Module.finrank ℝ V) (inf_of_le_left hz)
    rw [← hw]
    change Jump (fun t => mark (t ∈ S) w) (f a) w
    rw [he]
    exact jump_closed le_rfl w
  · have hbound := hk.image f.continuous
    have hSK : S ⊆ f '' K := image_mono hsub
    have hlo := hbound.bddBelow.mono hSK
    have hup := hbound.bddAbove.mono hSK
    obtain ⟨v, hv, hvf⟩ := Set.not_subset.mp hz
    change f v ≠ 0 at hvf
    let d := (f v)⁻¹ • v
    have hd : d ∈ C.dir := C.dir.smul_mem _ hv
    have hfd : f d = 1 := by simp [d, hvf]
    have hext {x : E} (hx : x ∈ C.carrier) : ∃ y ∈ S, ∃ z ∈ S, y < f x ∧ f x < z := by
      have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
      have hb := (C.along hx d hd).and (C.along hx (-d) (C.dir.neg_mem hd))
      obtain ⟨r, hr, h₁, h₂⟩ := (hpos.and (hb.filter_mono nhdsWithin_le_nhds)).exists
      refine ⟨_, mem_image_of_mem f h₂, _, mem_image_of_mem f h₁, ?_⟩
      simp [map_add, map_smul, hfd, hr]
    have hS : S = Ioo (sInf S) (sSup S) := by
      have hconn := (C.convex.isConnected ⟨a, ha⟩).image _ f.continuous.continuousOn
      refine Subset.antisymm ?_ (hconn.Ioo_csInf_csSup_subset hlo hup)
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, z, hz', hyx, hxz⟩ := hext hx
      exact ⟨(csInf_le hlo hy).trans_lt hyx, hxz.trans_le (le_csSup hup hz')⟩
    have hab : sInf S < sSup S := nonempty_Ioo.mp (hS ▸ (show S.Nonempty from ⟨_, a, ha, rfl⟩))
    refine ⟨sInf S, ?_⟩
    have hw : (-1 : ℤ) ^ Module.finrank ℝ C.dir = -w := by
      rw [← codim_cut C.dir f hz, pow_succ, mul_neg_one]
    have eqfun := congrArg (fun T : Set ℝ => fun t => mark (t ∈ T) w) hS
    change Jump (fun t => mark (t ∈ S) w) (sInf S) _
    rw [hw, eqfun]
    exact jump_open hab w

/-- The slicing induction for a compact convex set partitioned into relatively open convex cells.
The cells of a section are the intersections with the same hyperplane; empty ones count zero. -/
private theorem sweep {ι : Type*} [Fintype ι] (d : ℕ) (V : Submodule ℝ E)
    (hV : Module.finrank ℝ V = d) (K : Set E) (C : ι → Cell E) (hk : IsCompact K)
    (hc : Convex ℝ K) (hdir : ∀ x ∈ K, ∀ y ∈ K, x - y ∈ V)
    (hv : ∀ i, (C i).dir ≤ V) (hin : ∀ i, (C i).carrier ⊆ K)
    (hpart : ∀ x, ∑ i, mark (x ∈ (C i).carrier) 1 = mark (x ∈ K) 1) :
    ∑ i, mark (C i).carrier.Nonempty ((-1 : ℤ) ^ Module.finrank ℝ (C i).dir) =
      mark K.Nonempty 1 := by
  classical
  induction d using Nat.strong_induction_on generalizing V K C with
  | ind d ih =>
    rcases K.eq_empty_or_nonempty with he | hne
    · have hce i := Set.eq_empty_of_subset_empty (he ▸ hin i)
      simp [he, hce, mark]
    obtain ⟨x, hx⟩ := hne
    by_cases hzero : V = ⊥
    · have huniq (y) (hy : y ∈ K) : y = x := by
        have h := hdir y hy x hx
        rw [hzero] at h
        exact sub_eq_zero.mp h
      have he i : (C i).carrier.Nonempty ↔ x ∈ (C i).carrier :=
        ⟨fun ⟨y, hy⟩ => huniq y (hin i hy) ▸ hy, fun h => ⟨x, h⟩⟩
      have hd i : (C i).dir = ⊥ := bot_unique (hzero ▸ hv i)
      have hdim (i : ι) : Module.finrank ℝ (C i).dir = 0 :=
        (congrArg (fun W : Submodule ℝ E => Module.finrank ℝ W) (hd i)).trans (by simp)
      calc
        _ = ∑ i, mark (x ∈ (C i).carrier) 1 := Finset.sum_congr rfl fun i _ => by
          rw [he i, hdim i, pow_zero]
        _ = mark (x ∈ K) 1 := hpart x
        _ = mark K.Nonempty 1 := by simp [mark, hx, show K.Nonempty from ⟨x, hx⟩]
    obtain ⟨v, hvV, hv0⟩ := Set.not_subset.mp (show ¬ V ≤ ⊥ from fun h => hzero (bot_unique h))
    obtain ⟨f₀, hf₀, -⟩ := Submodule.exists_le_ker_of_notMem (p := (⊥ : Submodule ℝ E)) hv0
    let f := f₀.toContinuousLinearMap
    have hf : ¬ V ≤ f.toLinearMap.ker := fun h => hf₀ (h hvV)
    let V' := V ⊓ f.toLinearMap.ker
    have hlt : Module.finrank ℝ V' < d := by
      rw [← hV, ← codim_cut V f hf]
      exact Nat.lt_succ_self _
    let K' t := K ∩ {z | f z = t}
    have hrec (t : ℝ) : ∑ i, mark ((C i).cut f t).carrier.Nonempty
        ((-1 : ℤ) ^ Module.finrank ℝ ((C i).cut f t).dir) = mark (K' t).Nonempty 1 := by
      apply ih _ hlt V' rfl (K' t) (fun i => (C i).cut f t)
      · exact hk.inter_right (isClosed_eq f.continuous continuous_const)
      · exact hc.inter (convex_hyperplane f.toLinearMap.isLinear t)
      · intro a ha b hb
        exact ⟨hdir a ha.1 b hb.1, by change f (a - b) = 0; rw [map_sub, ha.2, hb.2, sub_self]⟩
      · exact fun i => inf_le_inf_right _ (hv i)
      · exact fun i => inter_subset_inter_left _ (hin i)
      · intro y
        by_cases hy : f y = t
        · simpa [Cell.cut, K', hy, mark] using hpart y
        · simp [Cell.cut, K', hy, mark]
    have hproj := eq_Icc_of_connected_compact
      ((hc.isConnected ⟨x, hx⟩).image _ f.continuous.continuousOn) (hk.image f.continuous)
    have hh (t : ℝ) : (K' t).Nonempty ↔ t ∈ f '' K :=
      ⟨fun ⟨y, hy, he⟩ => ⟨y, hy, he⟩, fun ⟨y, hy, he⟩ => ⟨y, hy, he⟩⟩
    have hab := nonempty_Icc.mp (hproj ▸ (show (f '' K).Nonempty from ⟨_, x, hx, rfl⟩))
    choose p hp using fun i => cell_jump (C i) f hk (hin i)
    have hj : Jump (fun t => mark (K' t).Nonempty 1) (sSup (f '' K)) 1 := by
      have eqfun : (fun t => mark (K' t).Nonempty 1) =
          (fun t => mark (t ∈ Icc (sInf (f '' K)) (sSup (f '' K))) 1) := by
        funext t
        rw [hh, ← hproj]
      rw [eqfun]
      exact jump_closed hab 1
    simpa [mark, show K.Nonempty from ⟨x, hx⟩] using sum_jumps hp hj hrec

private noncomputable def faceCell (F : Set E) (hF : Convex ℝ F) : Cell E where
  carrier := intrinsicInterior ℝ F
  dir := (affineSpan ℝ F).direction
  convex := by
    rw [convex_iff_segment_subset]
    intro x hx y hy
    have h := hF.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hx
      (subset_intrinsicClosure (intrinsicInterior_subset hy))
    exact (openSegment_subset_iff_segment_subset hx hy).1 h
  sub_mem := fun hx hy => AffineSubspace.vsub_mem_direction
    (mem_affineSpan ℝ (intrinsicInterior_subset hx))
    (mem_affineSpan ℝ (intrinsicInterior_subset hy))
  along := by
    rintro _ ⟨x, hx, rfl⟩ v hv
    let A := affineSpan ℝ F
    let g (t : ℝ) : A := ⟨t • v + (x : E), AffineSubspace.vadd_mem_of_mem_direction
      (A.direction.smul_mem t hv) x.property⟩
    have hg : Continuous g := Continuous.subtype_mk (by fun_prop) _
    have h0 : g 0 = x := Subtype.ext (by simp [g])
    filter_upwards [hg.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (h0 ▸ hx))]
      with t ht
    exact ⟨g t, ht, rfl⟩

/-- A point of a face which is not relatively interior lies on a proper exposed subface.
Separate in the direction space of the face, then extend the separator to the ambient space. -/
private theorem proper_subface {s : Finset E} {F : Set E} (hF : F ∈ faces s) {x : E}
    (hx : x ∈ F) (hn : x ∉ intrinsicInterior ℝ F) : ∃ G ∈ faces s, G ⊂ F ∧ x ∈ G := by
  classical
  let A := affineSpan ℝ F
  let p : A := ⟨x, mem_affineSpan ℝ hx⟩
  let : Nonempty A := ⟨p⟩
  let e := (AffineIsometryEquiv.vaddConst ℝ p).toHomeomorph
  let T : Set A := (↑) ⁻¹' F
  let Q := e ⁻¹' T
  have cv := hF.convex (convex_convexHull ℝ _)
  have hQ : Convex ℝ Q := cv.affine_preimage
    (A.subtype.comp (AffineEquiv.vaddConst ℝ p).toAffineMap)
  have he : interior Q = e ⁻¹' interior T := (e.preimage_interior T).symm
  have h0 : (0 : A.direction) ∉ interior Q := by
    rw [he]
    exact fun h => hn ⟨e 0, h, by simp [e, p]⟩
  have hi : (interior Q).Nonempty := by
    obtain ⟨_, y, hy, rfl⟩ := (intrinsicInterior_nonempty cv).mpr ⟨x, hx⟩
    exact ⟨e.symm y, he ▸ (show e.symm y ∈ e ⁻¹' interior T by simpa using hy)⟩
  obtain ⟨g, hg, hmax⟩ := geometric_hahn_banach_of_nonempty_interior_point hQ h0 hi
  obtain ⟨l, hext, -⟩ := exists_extension_norm_eq A.direction g
  have hle (y : E) (hy : y ∈ F) : l y ≤ l x := by
    let v : A.direction :=
      ⟨y - x, AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ hy) p.property⟩
    have hv : v ∈ Q := by change (y - x) + x ∈ F; simpa using hy
    have h := hmax v hv
    rw [← hext, map_zero] at h
    change l (y - x) ≤ 0 at h
    rwa [map_sub, sub_nonpos] at h
  let G := l.toExposed F
  have hG : IsExposed ℝ F G := ContinuousLinearMap.toExposed.isExposed
  refine ⟨G, mem_faces_of_isExposed hF hG, ⟨hG.subset, ?_⟩, hx, hle⟩
  intro hFG
  have hker : A.direction ≤ l.toLinearMap.ker := by
    rw [show A.direction = vectorSpan ℝ F from direction_affineSpan ℝ F,
      vectorSpan_eq_span_vsub_set_right ℝ hx, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    change l (y - x) = 0
    rw [map_sub, sub_eq_zero]
    exact (hle y hy).antisymm ((hFG hy).2 x hx)
  apply hg
  ext v
  exact (hext v).symm.trans (hker v.property)

omit [FiniteDimensional ℝ E] in
/-- Any exposed face containing a relative-interior point of another contains that whole face. -/
private theorem subset_of_interior {s : Finset E} {F G : Set E} (hF : F ∈ faces s)
    (hG : G ∈ faces s) {x : E} (hx : x ∈ intrinsicInterior ℝ F) (hxG : x ∈ G) : F ⊆ G := by
  obtain ⟨l, hl⟩ := hG ⟨x, hxG⟩
  rw [hl] at hxG ⊢
  intro y hy
  refine ⟨hF.subset hy, fun z hz => (hxG.2 z hz).trans ?_⟩
  by_contra! hlt
  let C := faceCell F (hF.convex (convex_convexHull ℝ _))
  have hd : x - y ∈ C.dir := AffineSubspace.vsub_mem_direction
    (mem_affineSpan ℝ (intrinsicInterior_subset hx)) (mem_affineSpan ℝ hy)
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hm⟩ := (hp.and ((C.along hx _ hd).filter_mono nhdsWithin_le_nhds)).exists
  have h := hxG.2 _ (hF.subset (intrinsicInterior_subset hm))
  rw [map_add, map_smul, map_sub, smul_eq_mul] at h
  exact (mul_pos hr (sub_pos.mpr hlt)).not_ge (by linarith)

private theorem unique_face {s : Finset E} {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) :
    ∃! F, F ∈ faces s ∧ x ∈ intrinsicInterior ℝ F := by
  let S := {F ∈ faces s | x ∈ F}
  have hfin : S.Finite := (faces_finite s).subset fun _ h => h.1
  have ht : convexHull ℝ (s : Set E) ∈ S := ⟨IsExposed.refl _, hx⟩
  obtain ⟨F, -, hm⟩ := hfin.exists_le_minimal ht
  have hF : F ∈ faces s := hm.prop.1
  have hxF : x ∈ F := hm.prop.2
  have hi : x ∈ intrinsicInterior ℝ F := by
    by_contra hn
    obtain ⟨G, hG, hGF, hxG⟩ := proper_subface hF hxF hn
    exact hGF.not_ge (hm.le_of_le (show G ∈ S from ⟨hG, hxG⟩) hGF.le)
  exact ⟨F, ⟨hF, hi⟩, fun G ⟨hG, h⟩ => (subset_of_interior hG hF h hxF).antisymm
    (subset_of_interior hF hG hi (intrinsicInterior_subset h))⟩

/-- **Euler–Poincaré relation.** For every nonempty finite set `s` of points in `ℝ^n`, the face
numbers of the polytope `P = conv s`, of dimension `d = dim P`, satisfy
`f_0 - f_1 + f_2 - ⋯ + (-1)^d f_d = 1`, where `f_d = 1` counts `P` itself. Equivalently
`f_0 - f_1 + ⋯ + (-1)^{d-1} f_{d-1} = 1 + (-1)^{d-1}`, the form in G. M. Ziegler,
"Face numbers of 4-polytopes and 3-spheres", Proc. ICM 2002, Section 2 (arXiv:math/0208073);
for `d = 3` this is Euler's equation `f_0 - f_1 + f_2 = 2`. -/
public theorem euler_poincare {n : ℕ} (s : Finset (EuclideanSpace ℝ (Fin n)))
    (hs : s.Nonempty) :
    ∑ k ∈ Finset.range (dim s + 1), (-1 : ℤ) ^ k * (faceNumber s k : ℤ) = 1 := by
  classical
  let K := convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin n)))
  let S := {F ∈ faces s | F.Nonempty}
  have hfin : S.Finite := (faces_finite s).subset fun _ h => h.1
  let := hfin.fintype
  let C (i : S) := faceCell i.val (i.property.1.convex (convex_convexHull ℝ _))
  let V := (affineSpan ℝ K).direction
  have hv (i : S) : (C i).dir ≤ V :=
    AffineSubspace.direction_le (affineSpan_mono ℝ i.property.1.subset)
  have hin (i : S) : (C i).carrier ⊆ K := intrinsicInterior_subset.trans i.property.1.subset
  have hpart (x) : ∑ i : S, mark (x ∈ (C i).carrier) 1 = mark (x ∈ K) 1 := by
    by_cases hx : x ∈ K
    · obtain ⟨F, ⟨hf, hi⟩, hu⟩ := unique_face (s := s) hx
      let j : S := ⟨F, hf, x, intrinsicInterior_subset hi⟩
      have he (i : S) : x ∈ (C i).carrier ↔ i = j :=
        ⟨fun h => Subtype.ext (hu i ⟨i.property.1, h⟩), fun h => h ▸ hi⟩
      simp [mark, he, hx]
    · have hnone (i : S) : x ∉ (C i).carrier := fun h => hx (hin i h)
      rw [show mark (x ∈ K) 1 = 0 by simp [mark, hx]]
      exact Finset.sum_eq_zero fun i _ => by simp [mark, hnone i]
  let deg (i : S) := Module.finrank ℝ (C i).dir
  have hdeg i : deg i ≤ dim s := Submodule.finrank_mono (hv i)
  have hsum := sweep (dim s) V rfl K C (s.finite_toSet.isCompact_convexHull ℝ)
    (convex_convexHull ℝ _) (fun _ ha _ hb => AffineSubspace.vsub_mem_direction
      (mem_affineSpan ℝ ha) (mem_affineSpan ℝ hb)) hv hin hpart
  have hn (i : S) : (C i).carrier.Nonempty :=
    (intrinsicInterior_nonempty (i.property.1.convex (convex_convexHull ℝ _))).mpr i.property.2
  have hχ : ∑ i : S, (-1 : ℤ) ^ deg i = 1 := by
    have hK : K.Nonempty := hs.to_set.convexHull
    simpa only [mark, hn, hK, ↓reduceIte, deg] using hsum
  refine Eq.trans ?_ hχ
  rw [← Finset.sum_fiberwise_of_maps_to (g := deg) (t := Finset.range (dim s + 1))
    (fun i _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hdeg i)))]
  apply Finset.sum_congr rfl
  intro k _
  let T := Finset.univ.filter fun i : S => deg i = k
  have hcard : T.card = faceNumber s k := by
    rw [← Set.ncard_coe_finset,
      ← Set.ncard_image_of_injective _ (Subtype.val_injective (p := (· ∈ S)))]
    apply congrArg Set.ncard
    ext F
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i.property.1, i.property.2, (Finset.mem_filter.mp hi).2⟩
    · rintro ⟨hf, hn', hd⟩
      exact ⟨⟨F, hf, hn'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩, rfl⟩
  change _ = ∑ i ∈ T, (-1 : ℤ) ^ deg i
  rw [Finset.sum_congr rfl (fun i hi => congrArg ((-1 : ℤ) ^ ·) (Finset.mem_filter.mp hi).2),
    Finset.sum_const, nsmul_eq_mul, hcard, mul_comm]

end MathlibExt.Geometry.Polytope.FaceNumbersWanted

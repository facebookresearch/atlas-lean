/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ModelTheory.MetricWuPlanes

/-!
# Reflection of a line in a metric Wu plane

Reflection in a non-isotropic axis takes the points of any line to points on a unique line.

## References

* [L. Beklemishev, A. Dmitrieva and J. A. Makowsky, *Axiomatizing origami planes*
  (2024, pp. 353–377; arXiv v2, §2, p. 9)][beklemishev2024origami].
-/

namespace WuPlane

open WuStructure

variable {Pt Ln : Type*} {S : WuStructure Pt Ln} (hS : S.IsMetricWuPlane)

include hS

private theorem join (A B : Pt) : ∃ l, S.Inc A l ∧ S.Inc B l := by
  by_cases h : A = B
  · obtain ⟨l, hl, -⟩ := hS.exists_not_isotropic A
    exact ⟨l, hl, h ▸ hl⟩
  · exact (hS.exists_unique_line _ _ h).exists

private theorem lines_eq {A B : Pt} {l k : Ln} (h : A ≠ B) (ha : S.Inc A l) (hb : S.Inc B l)
    (ha' : S.Inc A k) (hb' : S.Inc B k) : l = k :=
  (hS.exists_unique_line _ _ h).unique ⟨ha, hb⟩ ⟨ha', hb'⟩

private theorem cross_eq {A B : Pt} {l k : Ln} (h : l ≠ k) (ha : S.Inc A l) (hb : S.Inc B l)
    (ha' : S.Inc A k) (hb' : S.Inc B k) : A = B :=
  Classical.byContradiction fun e ↦ h (lines_eq hS e ha hb ha' hb')

private theorem off_line (l : Ln) : ∃ A, ¬ S.Inc A l := by
  obtain ⟨A, B, C, -, -, -, h⟩ := hS.exists_noncollinear
  by_contra! hall
  exact h ⟨l, hall A, hall B, hall C⟩

private theorem perp_parallel {l k m : Ln} (hl : S.Perp l k) (hm : S.Parallel k m) :
    S.Perp l m := by
  obtain ⟨A, -, -, hA, -⟩ := hS.exists_two_points m
  obtain ⟨n, ⟨hn, hAn⟩, -⟩ := hS.exists_unique_perp A l
  exact (hS.parallel_eq hAn hA (hS.parallel_of_perp l n k hn hl) hm.symm) ▸ hn

private theorem exists_symPoint (A M : Pt) : ∃ B, S.IsSymmetricPoint A M B := by
  by_cases e : A = M
  · exact ⟨A, Or.inl ⟨e, rfl⟩⟩
  obtain ⟨u, hAu, hMu⟩ := join hS A M
  obtain ⟨E, hEu⟩ := off_line hS u
  obtain ⟨B, D, t, v, s, d, f, h⟩ := IsSymmetricPoint.exists_construction hS hAu hMu hEu
  exact ⟨B, Or.inr ⟨e, u, t, v, s, d, f, E, D, hAu, hMu, hEu, h⟩⟩

-- With AE prescribed and the double B already known, recover the remaining auxiliary lines.
private theorem double_frame {A M E B : Pt} {u v : Ln} (hAM : A ≠ M) (hAu : S.Inc A u)
    (hMu : S.Inc M u) (hEu : ¬ S.Inc E u) (hAv : S.Inc A v) (hEv : S.Inc E v)
    (hB : S.IsSymmetricPoint A M B) : ∃ (D : Pt) (t s d f : Ln),
      S.Inc E t ∧ S.Parallel t u ∧ S.Inc M s ∧ S.Parallel s v ∧ S.Inc D t ∧ S.Inc D s ∧
      S.Inc E d ∧ S.Inc M d ∧ S.Inc D f ∧ S.Parallel f d ∧ S.Inc B f := by
  obtain ⟨B', D, t, w, s, d, f, h⟩ := IsSymmetricPoint.exists_construction hS hAu hMu hEu
  obtain rfl : B = B' := hS.isSymmetricPoint_unique hB
    (Or.inr ⟨hAM, u, t, w, s, d, f, E, D, hAu, hMu, hEu, h⟩)
  obtain ⟨het, htu, haw, hew, hms, hsw, hdt, hds, hed, hmd, hdf, hfd, -, hbf⟩ := h
  have hw : w = v := lines_eq hS (show A ≠ E from fun e ↦ hEu (e ▸ hAu)) haw hew hAv hEv
  exact ⟨D, t, s, d, f, het, htu, hms, hw ▸ hsw, hdt, hds, hed, hmd, hdf, hfd, hbf⟩

-- The first two steps on AM are M and its double. Neither a stop nor a return to A is possible.
private theorem symPoint_facts {A M B : Pt} {u : Ln} (h : S.IsSymmetricPoint A M B)
    (hne : A ≠ M) (hAu : S.Inc A u) (hMu : S.Inc M u) :
    S.Inc B u ∧ B ≠ M ∧ B ≠ A ∧ S.IsSymmetricPoint B M A := by
  obtain ⟨-, l, t, v, s, d, f, E, D, hAl, hMl, hEl, hEt, htl, hAv, hEv, hMs, hsv, hDt, hDs,
    hEd, hMd, hDf, hfd, hBl, hBf⟩ := h.resolve_left (fun e ↦ hne e.1)
  obtain rfl : l = u := lines_eq hS hne hAl hMl hAu hMu
  have hMv : ¬ S.Inc M v := fun hm ↦ hEl (lines_eq hS hne hAv hm hAl hMl ▸ hEv)
  have hDl := htl.not_inc_of_ne (fun e ↦ hEl (e ▸ hEt)) hDt
  have hDv := hsv.not_inc_of_ne (fun e ↦ hMv (e ▸ hMs)) hDs
  have nc : ¬ S.Collinear A E D := by
    rintro ⟨k, hak, hek, hdk⟩
    exact hDv (lines_eq hS (fun (e : A = E) ↦ hEl (e ▸ hAl)) hak hek hAv hEv ▸ hdk)
  have first : S.InfLinesStep l E D A M := ⟨hMl, s, v, hDs, hMs, hAv, hEv, hsv⟩
  have second : S.InfLinesStep l E D M B := ⟨hBl, f, d, hDf, hBf, hMd, hEd, hfd⟩
  have cycle := hS.infLines 1 3 le_rfl (by decide) A E D l t nc hAl hEl hDl hEt hDt htl
  have hBM : B ≠ M := by
    rintro rfl
    exact cycle (fun _ ↦ B) first (fun _ _ _ ↦ second) rfl
  have hBA : B ≠ A := by
    rintro rfl
    refine cycle (fun i ↦ if i = 2 then B else M) first (fun i hi hi' ↦ ?_) rfl
    obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
    · exact second
    · exact first
  exact ⟨hBl, hBM, hBA, Or.inr ⟨hBM, l, t, f, d, s, v, D, E, hBl, hMl, hDl, hDt, htl,
    hBf, hDf, hMd, hfd.symm, hEt, hEd, hDs, hMs, hEv, hsv.symm, hAl, hAv⟩⟩

-- Doubling two independent vectors from A gives a segment parallel to the original one.
private theorem double_join {A M E B C : Pt} {u v : Ln} (hAM : A ≠ M) (hAu : S.Inc A u)
    (hMu : S.Inc M u) (hEu : ¬ S.Inc E u) (hAv : S.Inc A v) (hEv : S.Inc E v)
    (hB : S.IsSymmetricPoint A M B) (hC : S.IsSymmetricPoint A E C) :
    ∃ f d, S.Inc B f ∧ S.Inc C f ∧ S.Inc M d ∧ S.Inc E d ∧ S.Parallel f d := by
  have hAE : A ≠ E := fun e ↦ hEu (e ▸ hAu)
  have hMv : ¬ S.Inc M v := fun hm ↦ hEu (lines_eq hS hAM hAv hm hAu hMu ▸ hEv)
  obtain ⟨D, t, s, d, f, het, htu, hms, hsv, hDt, hDs, hed, hmd, hDf, hfd, hbf⟩ :=
    double_frame hS hAM hAu hMu hEu hAv hEv hB
  obtain ⟨D', t', s', d', f', hmt', ht'v, hes', hs'u, hDt', hDs', hmd', hed', hDf', hf'd', hcf'⟩ :=
    double_frame hS hAE hAv hEv hMv hAu hMu hC
  have ht := hS.parallel_eq het hes' htu hs'u
  have hs := hS.parallel_eq hms hmt' hsv ht'v
  have hD : D = D' := cross_eq hS (fun (e : t = s) ↦ hEu
    ((hS.parallel_trans (e ▸ htu.symm) hsv).eq_of_inc hAu hAv ▸ hEv))
    hDt (ht ▸ hDs') hDs (hs ▸ hDt')
  have hd := lines_eq hS (fun (e : M = E) ↦ hEu (e ▸ hMu)) hmd hed hmd' hed'
  have hf := hS.parallel_eq (hD ▸ hDf) hDf' (hd ▸ hfd) hf'd'
  exact ⟨f, d, hbf, hf ▸ hcf', hmd, hed, hfd⟩

-- The auxiliary segment in the midpoint construction joins the doubles on two distinct rays.
private theorem midpoint_iff_double {A B M : Pt} :
    S.IsMidpoint A B M ↔ S.IsSymmetricPoint A M B := by
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨hab, u, v, n, k, E, C, hau, hbu, hvu, hav, hev, hea, hc, hcn,
      hbn, hek, hkn, hmu, hmk⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    have heu : ¬ S.Inc E u := fun h ↦ hvu (lines_eq hS hea hev hav h hau)
    obtain ⟨hcv, -, hca, -⟩ := symPoint_facts hS hc hea.symm hav hev
    have hcu : ¬ S.Inc C u := fun h ↦ hvu (lines_eq hS hca hcv hav h hau)
    have hnv : n ≠ v := fun e ↦ hvu (lines_eq hS hab hav (e ▸ hbn) hau hbu)
    have ham : A ≠ M := by
      rintro rfl
      have e := lines_eq hS hea hek hmk hev hav
      exact hnv ((e ▸ hkn).eq_of_inc hcv hcn).symm
    obtain ⟨B', hb'⟩ := exists_symPoint hS A M
    obtain ⟨f, d, hb'f, hcf, hmd, hed, hfd⟩ := double_join hS ham hau hmu heu hav hev hb' hc
    have ed := lines_eq hS (show E ≠ M from fun e ↦ heu (e ▸ hmu)) hed hmd hek hmk
    have ef := hS.parallel_eq hcf hcn (ed ▸ hfd) hkn.symm
    have hb'u := (symPoint_facts hS hb' ham hau hmu).1
    exact cross_eq hS (show u ≠ n from fun e ↦ hcu (e ▸ hcn)) hb'u hbu (ef ▸ hb'f) hbn ▸ hb'
  · intro h
    by_cases ham : A = M
    · obtain ⟨-, rfl⟩ := h.resolve_right (fun e ↦ e.1 ham)
      exact Or.inl ⟨rfl, ham.symm⟩
    obtain ⟨u, hau, hmu⟩ := join hS A M
    obtain ⟨hbu, -, hba, -⟩ := symPoint_facts hS h ham hau hmu
    obtain ⟨E, heu⟩ := off_line hS u
    obtain ⟨v, hav, hev⟩ := join hS A E
    obtain ⟨C, hc⟩ := exists_symPoint hS A E
    obtain ⟨f, d, hbf, hcf, hmd, hed, hfd⟩ := double_join hS ham hau hmu heu hav hev h hc
    exact Or.inr ⟨hba.symm, u, v, f, d, E, C, hau, hbu, fun e ↦ heu (e ▸ hev), hav, hev,
      fun e ↦ heu (e ▸ hau), hc, hcf, hbf, hed, hfd.symm, hmu, hmd⟩

private theorem symPoint_rev {A M B : Pt} (h : S.IsSymmetricPoint A M B) :
    S.IsSymmetricPoint B M A := by
  by_cases ham : A = M
  · obtain ⟨-, rfl⟩ := h.resolve_right (fun e ↦ e.1 ham)
    exact h
  obtain ⟨u, hau, hmu⟩ := join hS A M
  exact (symPoint_facts hS h ham hau hmu).2.2.2

-- On a perpendicular, reflection is point symmetry about its foot.
private theorem sym_iff_at_foot {A B M : Pt} {l k : Ln} (hl : ¬ S.IsIsotropic l)
    (hk : S.Perp l k) (hak : S.Inc A k) (hmk : S.Inc M k) (hml : S.Inc M l) :
    S.Sym B l A ↔ S.IsSymmetricPoint A M B := by
  have hkl : k ≠ l := fun e ↦ hl (e ▸ hk)
  constructor
  · rintro (⟨hba, N, n, hm, hbn, han, hnl, hn⟩ | ⟨rfl, hal⟩)
    · obtain rfl : n = k := (hS.exists_unique_perp A l).unique ⟨(hS.perp_comm _ _).mp hn, han⟩
        ⟨hk, hak⟩
      obtain ⟨-, u, _, _, _, _, _, hbu, hau, _, _, _, _, _, _, _, _, _, hnu, -⟩ :=
        hm.resolve_left (fun e ↦ hba e.1)
      have e := lines_eq hS hba hbu hau hbn han
      obtain rfl : N = M := cross_eq hS hkl (e ▸ hnu) hmk hnl hml
      exact symPoint_rev hS ((midpoint_iff_double hS).mp hm)
    · exact Or.inl ⟨cross_eq hS hkl hak hmk hal hml, rfl⟩
  · intro h
    by_cases ham : A = M
    · obtain ⟨-, rfl⟩ := h.resolve_right (fun e ↦ e.1 ham)
      exact Or.inr ⟨rfl, ham ▸ hml⟩
    obtain ⟨hbk, -, hba, hr⟩ := symPoint_facts hS h ham hak hmk
    exact Or.inl ⟨hba, M, k, (midpoint_iff_double hS).mpr hr, hbk, hak, hml,
      (hS.perp_comm _ _).mp hk⟩

private theorem foot {l : Ln} (hl : ¬ S.IsIsotropic l) (A : Pt) :
    ∃ k M, S.Perp l k ∧ S.Inc A k ∧ S.Inc M k ∧ S.Inc M l := by
  obtain ⟨k, ⟨hk, hak⟩, -⟩ := hS.exists_unique_perp A l
  obtain ⟨M, hmk, hml⟩ := exists_inc_of_not_parallel fun e ↦ hl (perp_parallel hS hk e)
  exact ⟨k, M, hk, hak, hmk, hml⟩

private theorem unique_mirror {l : Ln} (hl : ¬ S.IsIsotropic l) (A : Pt) :
    ∃! B, S.Sym B l A := by
  obtain ⟨k, M, hk, hak, hmk, hml⟩ := foot hS hl A
  have eqv := fun B ↦ sym_iff_at_foot (B := B) hS hl hk hak hmk hml
  obtain ⟨B, hb⟩ := exists_symPoint hS A M
  exact ⟨B, (eqv B).mpr hb, fun C hc ↦ hS.isSymmetricPoint_unique ((eqv C).mp hc) hb⟩

private theorem mirror_rev {l : Ln} {A B : Pt} (h : S.Sym B l A) : S.Sym A l B := by
  rcases h with ⟨hba, M, n, hm, hbn, han, hml, hn⟩ | ⟨rfl, hal⟩
  · exact Or.inl ⟨hba.symm, M, n, (midpoint_iff_double hS).mpr
      (symPoint_rev hS ((midpoint_iff_double hS).mp hm)), han, hbn, hml, hn⟩
  · exact Or.inr ⟨rfl, hal⟩

-- A pencil with a finite center, or the pencil of parallels of a line.
private def Ray (S : WuStructure Pt Ln) (c : Pt ⊕ Ln) (l : Ln) : Prop :=
  c.elim (fun O ↦ S.Inc O l) (fun d ↦ S.Parallel l d)

private def Base (c : Pt ⊕ Ln) (X : Pt) : Prop := c.elim (· = X) (fun _ ↦ False)

private theorem ray_through (c : Pt ⊕ Ln) (X : Pt) : ∃ l, Ray S c l ∧ S.Inc X l := by
  cases c with
  | inl O => exact join hS O X
  | inr d => obtain ⟨l, hx, hd⟩ := hS.exists_parallel d X; exact ⟨l, hd, hx⟩

omit hS in
private theorem base_mem {c : Pt ⊕ Ln} {X : Pt} {l : Ln} (hx : Base c X) (hl : Ray S c l) :
    S.Inc X l := by
  cases c with
  | inl O => exact (show O = X from hx) ▸ hl
  | inr d => exact False.elim hx

private theorem ray_eq {c : Pt ⊕ Ln} {X : Pt} {l k : Ln} (hl : Ray S c l) (hk : Ray S c k)
    (hx : ¬ Base c X) (hxl : S.Inc X l) (hxk : S.Inc X k) : l = k := by
  cases c with
  | inl O => exact lines_eq hS hx hl hxl hk hxk
  | inr d => exact hS.parallel_eq hxl hxk hl hk

private theorem perspective {c : Pt ⊕ Ln} {p q r : Ln} (hp : Ray S c p) (hq : Ray S c q)
    (hr : Ray S c r) :
    (∃ O, S.Inc O p ∧ S.Inc O q ∧ S.Inc O r) ∨
    (S.Parallel p q ∧ S.Parallel q r ∧ S.Parallel p r) := by
  cases c with
  | inl O => exact Or.inl ⟨O, hp, hq, hr⟩
  | inr d => exact Or.inr ⟨hS.parallel_trans hp (Parallel.symm hq),
      hS.parallel_trans hq (Parallel.symm hr), hS.parallel_trans hp (Parallel.symm hr)⟩

private structure RayPair (S : WuStructure Pt Ln) (c : Pt ⊕ Ln) where
  src : Pt
  dst : Pt
  line : Ln
  ray : Ray S c line
  hs : S.Inc src line
  hd : S.Inc dst line
  ns : ¬ Base c src
  nd : ¬ Base c dst
  moved : src ≠ dst

-- The segments between the source points and between the destination points are parallel.
private def Match {c : Pt ⊕ Ln} (p q : RayPair S c) : Prop :=
  ∃ l k, S.Inc p.src l ∧ S.Inc q.src l ∧ S.Inc p.dst k ∧ S.Inc q.dst k ∧ S.Parallel l k

omit hS in
private theorem Match.swap {c : Pt ⊕ Ln} {p q : RayPair S c} (h : Match p q) : Match q p := by
  obtain ⟨l, k, h₁, h₂, h₃, h₄, h₅⟩ := h
  exact ⟨l, k, h₂, h₁, h₄, h₃, h₅⟩

-- Project from the reference pair onto a different ray, keeping the segment direction.
private theorem new_pair {c : Pt ⊕ Ln} (p : RayPair S c) {X : Pt} (hx : ¬ S.Inc X p.line) :
    ∃ q : RayPair S c, q.src = X ∧ p.line ≠ q.line ∧ Match p q := by
  obtain ⟨r, hr, hxr⟩ := ray_through hS c X
  have hpr : p.line ≠ r := fun e ↦ hx (e ▸ hxr)
  have hsr : ¬ S.Inc p.src r := fun h ↦ hpr (ray_eq hS p.ray hr p.ns p.hs h)
  have hdr : ¬ S.Inc p.dst r := fun h ↦ hpr (ray_eq hS p.ray hr p.nd p.hd h)
  obtain ⟨l, hsl, hxl⟩ := join hS p.src X
  obtain ⟨k, hdk, hkl⟩ := hS.exists_parallel l p.dst
  obtain ⟨Y, hyr, hyk⟩ := exists_inc_of_not_parallel (ℓ := r) (m := k) fun hh ↦
    hsr ((hS.parallel_trans hh hkl).eq_of_inc hxr hxl ▸ hsl)
  have hY : ¬ S.Inc Y p.line := by
    intro hy
    have e := lines_eq hS (show p.dst ≠ Y from fun e ↦ hdr (e ▸ hyr)) hdk hyk p.hd hy
    exact hx ((e ▸ hkl).eq_of_inc p.hs hsl ▸ hxl)
  have hXY : X ≠ Y := by
    intro e
    have elk := hkl.eq_of_inc hyk (e ▸ hxl)
    exact hx (lines_eq hS p.moved hsl (elk ▸ hdk) p.hs p.hd ▸ hxl)
  exact ⟨⟨X, Y, r, hr, hxr, hyr, fun h ↦ hx (base_mem h p.ray),
    fun h ↦ hY (base_mem h p.ray), hXY⟩, rfl, hpr, l, k, hsl, hxl, hdk, hyk, hkl.symm⟩

-- Desargues gives the third parallel side; collinear triangles use uniqueness of parallels.
private theorem third_side {c : Pt ⊕ Ln} {p q r : RayPair S c} (hpq : p.line ≠ q.line)
    (hpr : p.line ≠ r.line) (hqr : q.line ≠ r.line) (hu : Match p q) (hv : Match p r) :
    Match q r := by
  obtain ⟨u, u', hpu, hqu, hpu', hqu', huu⟩ := hu
  obtain ⟨v, v', hpv, hrv, hpv', hrv', hvv⟩ := hv
  have hsq : p.src ≠ q.src := fun e ↦ hpq (ray_eq hS p.ray q.ray p.ns p.hs (e ▸ q.hs))
  have hsr : p.src ≠ r.src := fun e ↦ hpr (ray_eq hS p.ray r.ray p.ns p.hs (e ▸ r.hs))
  have hdq : p.dst ≠ q.dst := fun e ↦ hpq (ray_eq hS p.ray q.ray p.nd p.hd (e ▸ q.hd))
  have hdr : p.dst ≠ r.dst := fun e ↦ hpr (ray_eq hS p.ray r.ray p.nd p.hd (e ▸ r.hd))
  by_cases e : u = v
  · have e' := hS.parallel_eq hpu' hpv' (e ▸ huu.symm) hvv.symm
    exact ⟨u, u', hqu, e ▸ hrv, hqu', e' ▸ hrv', huu⟩
  have e' : u' ≠ v' := fun h ↦ e (hS.parallel_eq hpu hpv (h ▸ huu) hvv)
  have nc : ¬ S.Collinear p.src q.src r.src := by
    rintro ⟨l, hp, hq, hr⟩
    exact e ((lines_eq hS hsq hpu hqu hp hq).trans (lines_eq hS hsr hp hr hpv hrv))
  have nc' : ¬ S.Collinear p.dst q.dst r.dst := by
    rintro ⟨l, hp, hq, hr⟩
    exact e' ((lines_eq hS hdq hpu' hqu' hp hq).trans (lines_eq hS hdr hp hr hpv' hrv'))
  obtain ⟨w, hqw, hrw⟩ := join hS q.src r.src
  obtain ⟨w', hqw', hrw'⟩ := join hS q.dst r.dst
  exact ⟨w, w', hqw, hrw, hqw', hrw', hS.desargues_two _ _ _ _ _ _ w v u w' v' u' _ _ _
    nc nc' p.moved q.moved r.moved hqw hrw hpv hrv hpu hqu hqw' hrw' hpv' hrv' hpu' hqu'
    p.hs p.hd q.hs q.hd r.hs r.hd huu hvv hpq hqr hpr (perspective hS p.ray q.ray r.ray)⟩

private theorem off_pair {u v : Ln} (huv : u ≠ v) : ∃ Z, ¬ S.Inc Z u ∧ ¬ S.Inc Z v := by
  have pick : ∀ {l k : Ln}, l ≠ k → ∃ X, S.Inc X l ∧ ¬ S.Inc X k := by
    intro l k h
    obtain ⟨X, Y, hxy, hx, hy⟩ := hS.exists_two_points l
    by_cases hxk : S.Inc X k
    · exact ⟨Y, hy, fun hyk ↦ h (lines_eq hS hxy hx hy hxk hyk)⟩
    · exact ⟨X, hx, hxk⟩
  obtain ⟨X, hxu, hxv⟩ := pick huv
  obtain ⟨Y, hyv, hyu⟩ := pick huv.symm
  have hxy : X ≠ Y := fun e ↦ hyu (e ▸ hxu)
  obtain ⟨l, hxl, hyl⟩ := join hS X Y
  obtain ⟨Z, hz⟩ := exists_symPoint hS X Y
  obtain ⟨hzl, hzy, hzx, -⟩ := symPoint_facts hS hz hxy hxl hyl
  exact ⟨Z, fun h ↦ hyu (lines_eq hS hzx hzl hxl h hxu ▸ hyl),
    fun h ↦ hxv (lines_eq hS hzy hzl hyl h hyv ▸ hxl)⟩

-- Three reference pairs leave a reference ray available outside any two given rays.
private structure Frame (S : WuStructure Pt Ln) (c : Pt ⊕ Ln) where
  ref : Fin 3 → RayPair S c
  distinct : Function.Injective fun i ↦ (ref i).line
  sides : ∀ i j, Match (ref i) (ref j)

private theorem frame_at {c : Pt ⊕ Ln} (p : RayPair S c) : ∃ t : Frame S c, t.ref 0 = p := by
  obtain ⟨X, hx⟩ := off_line hS p.line
  obtain ⟨q, -, hpq, hq⟩ := new_pair hS p hx
  obtain ⟨Y, hyp, hyq⟩ := off_pair hS hpq
  obtain ⟨r, rfl, hpr, hr⟩ := new_pair hS p hyp
  have hqr : q.line ≠ r.line := fun e ↦ hyq (e ▸ r.hs)
  have hs := third_side hS hpq hpr hqr hq hr
  have refl (a : RayPair S c) : Match a a :=
    ⟨a.line, a.line, a.hs, a.hs, a.hd, a.hd, Or.inl rfl⟩
  refine ⟨⟨![p, q, r], ?_, ?_⟩, rfl⟩
  · intro i j e
    fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact (hpq e).elim
    | exact (hpq e.symm).elim
    | exact (hpr e).elim
    | exact (hpr e.symm).elim
    | exact (hqr e).elim
    | exact (hqr e.symm).elim
  · intro i j
    fin_cases i <;> fin_cases j <;> first
    | exact refl _
    | exact hq
    | exact hq.swap
    | exact hr
    | exact hr.swap
    | exact hs
    | exact hs.swap

omit hS in
private theorem Frame.avoid {c : Pt ⊕ Ln} (t : Frame S c) (l k : Ln) :
    ∃ i, (t.ref i).line ≠ l ∧ (t.ref i).line ≠ k := by
  have h₁ : (t.ref 0).line ≠ (t.ref 1).line := fun e ↦ (by decide : (0 : Fin 3) ≠ 1) (t.distinct e)
  have h₂ : (t.ref 0).line ≠ (t.ref 2).line := fun e ↦ (by decide : (0 : Fin 3) ≠ 2) (t.distinct e)
  have h₃ : (t.ref 1).line ≠ (t.ref 2).line := fun e ↦ (by decide : (1 : Fin 3) ≠ 2) (t.distinct e)
  by_contra! h
  by_cases e : (t.ref 0).line = l
  · exact h₃ ((h 1 (e ▸ h₁.symm)).trans (h 2 (e ▸ h₂.symm)).symm)
  have h₀ := h 0 e
  by_cases e₁ : (t.ref 1).line = l
  · exact h₂ (h₀.trans (h 2 (e₁ ▸ h₃.symm)).symm)
  · exact h₁ (h₀.trans (h 1 e₁).symm)

private def Fits {c : Pt ⊕ Ln} (t : Frame S c) (q : RayPair S c) : Prop :=
  ∀ i, (t.ref i).line ≠ q.line → Match (t.ref i) q

private theorem fits_at {c : Pt ⊕ Ln} (t : Frame S c) {X : Pt} (hx : ¬ Base c X) :
    ∃ q : RayPair S c, q.src = X ∧ Fits t q := by
  obtain ⟨l, hl, hxl⟩ := ray_through hS c X
  obtain ⟨i, hi, -⟩ := t.avoid l l
  obtain ⟨q, rfl, hiq, hq⟩ := new_pair hS (t.ref i) (fun hm ↦ hi
    (ray_eq hS (t.ref i).ray hl hx hm hxl))
  refine ⟨q, rfl, fun j hj ↦ ?_⟩
  by_cases e : i = j
  · exact e ▸ hq
  · exact third_side hS (fun he ↦ e (t.distinct he)) hiq hj (t.sides i j) hq

private def RayPair.flip {c : Pt ⊕ Ln} (p : RayPair S c) : RayPair S c :=
  ⟨p.dst, p.src, p.line, p.ray, p.hd, p.hs, p.nd, p.ns, p.moved.symm⟩

omit hS in
private theorem Match.flip {c : Pt ⊕ Ln} {p q : RayPair S c} (h : Match p q) :
    Match p.flip q.flip := by
  obtain ⟨l, k, hp, hq, hp', hq', hk⟩ := h
  exact ⟨k, l, hp', hq', hp, hq, hk.symm⟩

private theorem same_image {c : Pt ⊕ Ln} {a p q : RayPair S c} (hap : a.line ≠ p.line)
    (haq : a.line ≠ q.line) (hp : Match a p) (hq : Match a q) (e : p.src = q.src) :
    p.dst = q.dst := by
  obtain ⟨u, u', hau, hpu, hau', hpu', huu⟩ := hp
  obtain ⟨v, v', hav, hqv, hav', hqv', hvv⟩ := hq
  have hpp := ray_eq hS p.ray q.ray p.ns p.hs (e ▸ q.hs)
  have has : a.src ≠ p.src := fun he ↦ hap (ray_eq hS a.ray p.ray a.ns a.hs (he ▸ p.hs))
  have huv := lines_eq hS has hau hpu hav (e ▸ hqv)
  have huv' := hS.parallel_eq hau' hav' (huv ▸ huu.symm) hvv.symm
  exact cross_eq hS (show u' ≠ q.line from fun he ↦ haq
    (ray_eq hS a.ray q.ray a.nd a.hd (he ▸ hau'))) hpu' (huv' ▸ hqv') (hpp ▸ p.hd) q.hd

-- The center stays fixed. Every other displacement must agree with the reference pairs.
private def Travels {c : Pt ⊕ Ln} (t : Frame S c) (X Y : Pt) : Prop :=
  (Base c X ∧ X = Y) ∨ ∃ p : RayPair S c, Fits t p ∧ p.src = X ∧ p.dst = Y

private theorem travel_eq {c : Pt ⊕ Ln} {t : Frame S c} {X Y U V : Pt}
    (h : Travels t X Y) (h' : Travels t U V) : X = U ↔ Y = V := by
  rcases h with ⟨hx, rfl⟩ | ⟨p, hp, rfl, rfl⟩ <;> rcases h' with ⟨hu, rfl⟩ | ⟨q, hq, rfl, rfl⟩
  · rfl
  · exact ⟨fun e ↦ (q.ns (e ▸ hx)).elim, fun e ↦ (q.nd (e ▸ hx)).elim⟩
  · exact ⟨fun e ↦ (p.ns (e ▸ hu)).elim, fun e ↦ (p.nd (e ▸ hu)).elim⟩
  · obtain ⟨i, hi, hj⟩ := t.avoid p.line q.line
    exact ⟨same_image hS hi hj (hp i hi) (hq i hj),
      same_image hS (p := p.flip) (a := (t.ref i).flip) (q := q.flip) hi hj
        (hp i hi).flip (hq i hj).flip⟩

private theorem travel_sides {c : Pt ⊕ Ln} {t : Frame S c} {X Y U V : Pt}
    (h : Travels t X Y) (h' : Travels t U V) :
    ∃ l k, S.Inc X l ∧ S.Inc U l ∧ S.Inc Y k ∧ S.Inc V k ∧ S.Parallel l k := by
  rcases h with ⟨hx, rfl⟩ | ⟨p, hp, rfl, rfl⟩ <;> rcases h' with ⟨hu, rfl⟩ | ⟨q, hq, rfl, rfl⟩
  · obtain ⟨l, hxl, hul⟩ := join hS X U
    exact ⟨l, l, hxl, hul, hxl, hul, Or.inl rfl⟩
  · have hxl := base_mem hx q.ray
    exact ⟨_, _, hxl, q.hs, hxl, q.hd, Or.inl rfl⟩
  · have hul := base_mem hu p.ray
    exact ⟨_, _, p.hs, hul, p.hd, hul, Or.inl rfl⟩
  · by_cases e : p.line = q.line
    · exact ⟨_, _, e ▸ p.hs, q.hs, e ▸ p.hd, q.hd, Or.inl rfl⟩
    obtain ⟨i, hi, hj⟩ := t.avoid p.line q.line
    exact third_side hS hi hj e (hp i hi) (hq i hj)

private structure Dilatation (S : WuStructure Pt Ln) (c : Pt ⊕ Ln) where
  pt : Pt → Pt
  ln : Ln → Ln
  inj : Function.Injective pt
  inc : ∀ {X l}, S.Inc X l ↔ S.Inc (pt X) (ln l)
  par : ∀ l, S.Parallel (ln l) l
  fixes : ∀ {l}, Ray S c l → ln l = l

-- Extend a prescribed displacement along one ray to a dilatation of the plane.
private theorem dilatation_at {c : Pt ⊕ Ln} (p : RayPair S c) :
    ∃ D : Dilatation S c, D.pt p.src = p.dst := by
  classical
  obtain ⟨t, ht⟩ := frame_at hS p
  have total (X : Pt) : ∃ Y, Travels t X Y := by
    by_cases hx : Base c X
    · exact ⟨X, Or.inl ⟨hx, rfl⟩⟩
    obtain ⟨q, hq, hf⟩ := fits_at hS t hx
    exact ⟨q.dst, Or.inr ⟨q, hf, hq, rfl⟩⟩
  choose f hf using total
  have inj : Function.Injective f := fun {X Y} ↦ (travel_eq hS (hf X) (hf Y)).mpr
  have image (l : Ln) : ∃ k, S.Parallel k l ∧ ∀ X, S.Inc X l ↔ S.Inc (f X) k := by
    obtain ⟨A, -, -, hal, -⟩ := hS.exists_two_points l
    obtain ⟨k, hak, hkl⟩ := hS.exists_parallel l (f A)
    refine ⟨k, hkl, fun X ↦ ?_⟩
    by_cases e : A = X
    · subst X
      exact iff_of_true hal hak
    obtain ⟨u, v, hau, hxu, hav, hxv, huv⟩ := travel_sides hS (hf A) (hf X)
    constructor
    · intro hxl
      have eu := lines_eq hS e hau hxu hal hxl
      exact hS.parallel_eq hav hak (eu ▸ huv.symm) hkl ▸ hxv
    · intro hxk
      have ev := lines_eq hS (inj.ne e) hav hxv hak hxk
      exact (hS.parallel_trans (ev ▸ huv) hkl).eq_of_inc hau hal ▸ hxu
  choose g hg hi using image
  have fixes {l : Ln} (hr : Ray S c l) : g l = l := by
    obtain ⟨X, -, -, hxl, -⟩ := hS.exists_two_points l
    apply (hg l).eq_of_inc ((hi l X).mp hxl)
    rcases hf X with ⟨-, e⟩ | ⟨q, -, eq, eq'⟩
    · exact e ▸ hxl
    · exact ray_eq hS q.ray hr q.ns q.hs (eq ▸ hxl) ▸ eq' ▸ q.hd
  refine ⟨⟨f, g, inj, fun {X l} ↦ hi l X, hg, fixes⟩, ?_⟩
  have hp : Travels t p.src p.dst := Or.inr ⟨p, fun i _ ↦ ht ▸ t.sides i 0, rfl, rfl⟩
  exact (travel_eq hS (hf p.src) hp).mp rfl

private theorem Dilatation.parallel {c : Pt ⊕ Ln} (D : Dilatation S c) {l k : Ln}
    (h : S.Parallel l k) : S.Parallel (D.ln l) (D.ln k) :=
  hS.parallel_trans (hS.parallel_trans (D.par l) h) (D.par k).symm

private theorem Dilatation.symPoint {c : Pt ⊕ Ln} (D : Dilatation S c) {A M B : Pt}
    (h : S.IsSymmetricPoint A M B) : S.IsSymmetricPoint (D.pt A) (D.pt M) (D.pt B) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hne, u, t, v, s, d, f, E, Z, hau, hmu, heu, het, htu, hav, hev,
    hms, hsv, hzt, hzs, hed, hmd, hzf, hfd, hbu, hbf⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨D.inj.ne hne, D.ln u, D.ln t, D.ln v, D.ln s, D.ln d, D.ln f, D.pt E, D.pt Z,
      D.inc.mp hau, D.inc.mp hmu, heu ∘ D.inc.mpr, D.inc.mp het, D.parallel hS htu, D.inc.mp hav,
      D.inc.mp hev, D.inc.mp hms, D.parallel hS hsv, D.inc.mp hzt, D.inc.mp hzs, D.inc.mp hed,
      D.inc.mp hmd, D.inc.mp hzf, D.parallel hS hfd, D.inc.mp hbu, D.inc.mp hbf⟩

private theorem Dilatation.mirror {c : Pt ⊕ Ln} (D : Dilatation S c) {l : Ln}
    (hl : ¬ S.IsIsotropic l) (hr : Ray S c l) {A B : Pt} (hb : S.Sym B l A) :
    S.Sym (D.pt B) l (D.pt A) := by
  obtain ⟨k, M, hk, hak, hmk, hml⟩ := foot hS hl A
  apply (sym_iff_at_foot hS hl (perp_parallel hS hk (D.par k).symm) (D.inc.mp hak)
    (D.inc.mp hmk) (D.fixes hr ▸ D.inc.mp hml)).mpr
  exact D.symPoint hS ((sym_iff_at_foot hS hl hk hak hmk hml).mp hb)

-- The axis and input line belong to the same pencil. Moving one input point along its ray
-- moves its mirror along a single output ray.
private theorem pencil_image {c : Pt ⊕ Ln} {l u : Ln} (hl : ¬ S.IsIsotropic l) (hr : Ray S c l)
    (hu : Ray S c u) : ∃ v, ∀ A B, S.Inc A u → S.Sym B l A → S.Inc B v := by
  obtain ⟨A₁, A₂, hne, h₁, h₂⟩ := hS.exists_two_points u
  have pick : ∃ A, S.Inc A u ∧ ¬ Base c A := by
    cases c with
    | inl O =>
      by_cases e : O = A₁
      · exact ⟨A₂, h₂, e ▸ hne⟩
      · exact ⟨A₁, h₁, e⟩
    | inr d => exact ⟨A₁, h₁, id⟩
  obtain ⟨A, hau, ha⟩ := pick
  obtain ⟨B, hb⟩ := (unique_mirror hS hl A).exists
  obtain ⟨v, hv, hbv⟩ := ray_through hS c B
  refine ⟨v, fun X Y hxu hy ↦ ?_⟩
  by_cases hx : Base c X
  · have e : Y = X := (unique_mirror hS hl X).unique hy (Or.inr ⟨rfl, base_mem hx hr⟩)
    exact e ▸ base_mem hx hv
  by_cases e : A = X
  · exact (unique_mirror hS hl X).unique hy (e ▸ hb) ▸ hbv
  let p : RayPair S c := ⟨A, X, u, hu, hau, hxu, ha, hx, e⟩
  obtain ⟨D, hD⟩ := dilatation_at hS p
  have hAX : D.pt A = X := hD
  have hY : Y = D.pt B := (unique_mirror hS hl X).unique hy (hAX ▸ D.mirror hS hl hr hb)
  exact hY ▸ D.fixes hv ▸ D.inc.mp hbv

omit hS

/-- **Symmetric lines exist.** In a metric Wu plane, for every line $\ell$ that is not isotropic
($\ell \not\perp \ell$) and every line $\ell_1$, the points symmetric with respect to $\ell$ to the
points of $\ell_1$ lie on a unique line: some line $\ell_2$ is the symmetric line of $\ell_1$ with
respect to $\ell$.

Source: L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", in *Dick de
Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R. Iemhoff and F. Yang),
Outstanding Contributions to Logic, Springer, 2024, pp. 353–377, doi:10.1007/978-3-031-47921-2_12;
read as arXiv:2012.03250v2, <https://arxiv.org/abs/2012.03250v2>: Section 2, p. 9 (the symmetric
line of a line with respect to a non-isotropic line). The source does not prove it. -/
public theorem WuStructure.IsMetricWuPlane.exists_isSymmetricLine {Pt Ln : Type*}
    {S : WuStructure Pt Ln} (hS : S.IsMetricWuPlane) {ℓ : Ln} (hℓ : ¬ S.IsIsotropic ℓ)
    (ℓ₁ : Ln) : ∃ ℓ₂ : Ln, S.IsSymmetricLine ℓ₁ ℓ ℓ₂ := by
  obtain ⟨c, hc, hc₁⟩ : ∃ c : Pt ⊕ Ln, Ray S c ℓ ∧ Ray S c ℓ₁ := by
    by_cases h : S.Parallel ℓ₁ ℓ
    · exact ⟨.inr ℓ, Or.inl rfl, h⟩
    · obtain ⟨O, hO₁, hO⟩ := exists_inc_of_not_parallel h
      exact ⟨.inl O, hO, hO₁⟩
  obtain ⟨ℓ₂, contains⟩ := pencil_image hS hℓ hc hc₁
  obtain ⟨A, C, hac, ha, hc'⟩ := hS.exists_two_points ℓ₁
  obtain ⟨B, hb⟩ := (unique_mirror hS hℓ A).exists
  obtain ⟨D, hd⟩ := (unique_mirror hS hℓ C).exists
  have hbd : B ≠ D := fun e ↦ hac ((unique_mirror hS hℓ D).unique
    (e ▸ mirror_rev hS hb) (mirror_rev hS hd))
  refine ⟨ℓ₂, hℓ, fun m ↦ ⟨fun hm ↦ ?_, fun e ↦ e ▸ contains⟩⟩
  exact lines_eq hS hbd (hm A B ha hb) (hm C D hc' hd) (contains A B ha hb) (contains C D hc' hd)

end WuPlane

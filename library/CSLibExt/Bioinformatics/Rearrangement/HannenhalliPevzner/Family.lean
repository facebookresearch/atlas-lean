/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.HannenhalliPevzner.Gaps

/-!
# Noncrossing families of blocks on a circle

A family of blocks, finite sets of positions on a circle, is *noncrossing* when the blocks are
pairwise disjoint and each block lies in one gap of every other. Such a family has the structure of
a tree: the relation `Sep U V W` that `U` separates `V` from `W` is the betweenness of a tree whose
vertices carry the blocks. This module derives the properties of `Sep` that the hurdle calculus
needs.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner

variable {α : Type*} (P : α → Finset ℕ)

/-- `U` separates `V` from `W`: some point of `V` and some point of `W` are in different gaps of
`U`. -/
def Sep (U V W : α) : Prop := U ≠ V ∧ U ≠ W ∧ ∃ x ∈ P V, ∃ y ∈ P W, ¬ Sg (P U) x y

/-- A noncrossing family of blocks. -/
structure NCFam (𝒲 : Finset α) : Prop where
  /-- Every block is nonempty. -/
  nonempty : ∀ U ∈ 𝒲, (P U).Nonempty
  /-- Different blocks are disjoint. -/
  disj : ∀ U ∈ 𝒲, ∀ V ∈ 𝒲, U ≠ V → Disjoint (P U) (P V)
  /-- All points of a block lie in one gap of another block. -/
  gap : ∀ U ∈ 𝒲, ∀ V ∈ 𝒲, U ≠ V → ∀ x ∈ P V, ∀ y ∈ P V, Sg (P U) x y

variable {P} {𝒲 : Finset α}

theorem cov_aa {u1 u2 v1 v2 : ℕ} (hv : ∀ x, x = v1 ∨ x = v2 → ¬ Out u1 u2 x)
    (hu : ∀ x, x = u1 ∨ x = u2 → ¬ Out v1 v2 x) (n3 : u2 ≠ v1) (n4 : u2 ≠ v2) : False := by
  have := hv v1 (Or.inl rfl); have := hv v2 (Or.inr rfl)
  have := hu u1 (Or.inl rfl); have := hu u2 (Or.inr rfl)
  unfold Out at *; omega

theorem cov_in {u1 u2 v1 v2 z : ℕ} (h1 : ¬ Out u1 u2 v1) (h2 : ¬ Out u1 u2 v2)
    (hz : z ∈ Set.uIoo v1 v2) :
    z ∈ Set.uIoo u1 u2 := by
  unfold Out at *
  simp only [← Set.Ioo_min_max, Set.mem_Ioo] at *; omega

theorem cov_dd {u1 u2 v1 v2 z : ℕ} (hz1 : z ∈ Set.uIoo u1 u2) (hz2 : z ∈ Set.uIoo v1 v2)
    (h1 : v1 ∉ Set.uIoo u1 u2) (h2 : v2 ∉ Set.uIoo u1 u2) (h3 : u1 ∉ Set.uIoo v1 v2)
    (h4 : u2 ∉ Set.uIoo v1 v2) (n1 : u1 ≠ v1) (n2 : u1 ≠ v2)
    (n3 : u2 ≠ v1) (n4 : u2 ≠ v2) : False := by
  have n : u1 ≠ v1 ∧ u1 ≠ v2 ∧ u2 ≠ v1 ∧ u2 ≠ v2 := ⟨n1, n2, n3, n4⟩
  simp only [← Set.Ioo_min_max, Set.mem_Ioo] at *; omega

theorem strict_of_not_out {a b x : ℕ} (h : ¬ Out a b x) (h1 : x ≠ a) (h2 : x ≠ b) :
    x ∈ Set.uIoo a b := by
  unfold Out at *
  simp only [← Set.Ioo_min_max, Set.mem_Ioo] at *; omega

/-- **Covering.** For two blocks of a noncrossing family, every position outside both blocks is in
the gap of the first that contains the second, or in the gap of the second that contains the
first. -/
theorem cov (hW : NCFam P 𝒲) {U V : α} (hU : U ∈ 𝒲) (hV : V ∈ 𝒲) (hUV : U ≠ V) {u0 v0 z : ℕ}
    (hu0 : u0 ∈ P U) (hv0 : v0 ∈ P V) (hzU : z ∉ P U) (hzV : z ∉ P V) :
    Sg (P U) v0 z ∨ Sg (P V) u0 z := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨c1, c2⟩ := hcon
  obtain ⟨⟨u1, hu1, a1⟩, ⟨u2, hu2, a2⟩⟩ := (not_sg_iff _ _ _).mp c1
  obtain ⟨⟨v1, hv1, b1⟩, ⟨v2, hv2, b2⟩⟩ := (not_sg_iff _ _ _).mp c2
  have hd := Finset.disjoint_left.mp (hW.disj U hU V hV hUV)
  have ne : ∀ {x y : ℕ}, x ∈ P U → y ∈ P V → x ≠ y := fun hx hy e => hd hx (e ▸ hy)
  have hne2 : z ≠ u2 := fun e => hzU (e ▸ hu2)
  have hne3 : z ≠ v2 := fun e => hzV (e ▸ hv2)
  have h1 := in_out_dich a1 a2 (ne hu2 hv0).symm hne2
  have h2 := in_out_dich b1 b2 (ne hu0 hv2) hne3
  have s1 := hW.gap V hV U hU hUV.symm u1 hu1 u2 hu2
  have t3 := hW.gap U hU V hV hUV v1 hv1 v2 hv2
  rw [sg_iff] at s1 t3
  rcases h1 with ⟨i1, j1⟩ | ⟨i1, j1⟩ <;> rcases h2 with ⟨i2, j2⟩ | ⟨i2, j2⟩
  · rcases s1 with s1 | s1
    · exact s1 v0 hv0 i1
    rcases t3 with t3 | t3
    · exact t3 u0 hu0 i2
    exact cov_aa (fun x hx => by rcases hx with rfl | rfl <;> [exact s1 _ hv1; exact s1 _ hv2])
      (fun x hx => by rcases hx with rfl | rfl <;> [exact t3 _ hu1; exact t3 _ hu2])
      (ne hu2 hv1) (ne hu2 hv2)
  · rcases s1 with s1 | s1
    · exact s1 v0 hv0 i1
    exact j1 (cov_in (s1 v1 hv1) (s1 v2 hv2) i2)
  · rcases t3 with t3 | t3
    · exact t3 u0 hu0 i2
    exact j2 (cov_in (t3 u1 hu1) (t3 u2 hu2) i1)
  · have hs : ∀ v ∈ P V, v ∉ Set.uIoo u1 u2 := by
      rcases s1 with s1 | s1
      · exact s1
      · exact absurd (strict_of_not_out (s1 v0 hv0) (ne hu1 hv0).symm (ne hu2 hv0).symm) j1
    have ht : ∀ u ∈ P U, u ∉ Set.uIoo v1 v2 := by
      rcases t3 with t3 | t3
      · exact t3
      · exact absurd (strict_of_not_out (t3 u0 hu0) (ne hu0 hv1) (ne hu0 hv2)) j2
    exact cov_dd i1 i2 (hs v1 hv1) (hs v2 hv2) (ht u1 hu1) (ht u2 hu2) (ne hu1 hv1) (ne hu1 hv2)
      (ne hu2 hv1) (ne hu2 hv2)

theorem mem_not_mem (hW : NCFam P 𝒲) {U V : α} (hU : U ∈ 𝒲) (hV : V ∈ 𝒲) (hUV : U ≠ V) {x : ℕ}
    (hx : x ∈ P V) : x ∉ P U := fun h => Finset.disjoint_left.mp (hW.disj U hU V hV hUV) h hx

/-- With a noncrossing family, `Sep U V W` holds for all points of `V` and `W` as soon as it holds
for some. -/
theorem sep_iff_all (hW : NCFam P 𝒲) {U V W : α} (hU : U ∈ 𝒲) (hV : V ∈ 𝒲) (hW' : W ∈ 𝒲) :
    Sep P U V W ↔ U ≠ V ∧ U ≠ W ∧ ∀ x ∈ P V, ∀ y ∈ P W, ¬ Sg (P U) x y := by
  constructor
  · rintro ⟨hUV, hUW, x0, hx0, y0, hy0, h⟩
    refine ⟨hUV, hUW, fun x hx y hy hxy => h ?_⟩
    have n1 := mem_not_mem hW hU hV hUV hx0
    have n2 := mem_not_mem hW hU hW' hUW hy0
    have n3 := mem_not_mem hW hU hV hUV hx
    have n4 := mem_not_mem hW hU hW' hUW hy
    exact ((hW.gap U hU V hV hUV x0 hx0 x hx).trans n1 n3 n4 hxy).trans n1 n4 n2
      (hW.gap U hU W hW' hUW y hy y0 hy0)
  · rintro ⟨hUV, hUW, h⟩
    obtain ⟨x, hx⟩ := hW.nonempty V hV
    obtain ⟨y, hy⟩ := hW.nonempty W hW'
    exact ⟨hUV, hUW, x, hx, y, hy, h x hx y hy⟩

theorem sep_symm {U V W : α} (h : Sep P U V W) : Sep P U W V := by
  obtain ⟨h1, h2, x, hx, y, hy, h⟩ := h
  exact ⟨h2, h1, y, hy, x, hx, fun hs => h hs.symm⟩

theorem not_sep_self (hW : NCFam P 𝒲) {U V : α} (hU : U ∈ 𝒲) (hV : V ∈ 𝒲) : ¬ Sep P U V V := by
  intro h
  obtain ⟨-, -, h⟩ := (sep_iff_all hW hU hV hV).mp h
  obtain ⟨x, hx⟩ := hW.nonempty V hV
  exact h x hx x hx (Sg.refl _ _)

theorem sep_ne {U V W : α} (hW : NCFam P 𝒲) (hU : U ∈ 𝒲) (hV : V ∈ 𝒲) (h : Sep P U V W) :
    V ≠ W := fun e => not_sep_self hW hU hV (e ▸ h)

/-- Being in the same gap of `U` is transitive. -/
theorem not_sep_trans (hW : NCFam P 𝒲) {U V W X : α} (hU : U ∈ 𝒲) (hV : V ∈ 𝒲) (hW' : W ∈ 𝒲)
    (hX : X ∈ 𝒲) (hUV : U ≠ V) (hUW : U ≠ W) (hUX : U ≠ X) (h1 : ¬ Sep P U V W)
    (h2 : ¬ Sep P U W X) : ¬ Sep P U V X := by
  intro h
  rw [sep_iff_all hW hU hV hX] at h
  rw [sep_iff_all hW hU hV hW'] at h1
  rw [sep_iff_all hW hU hW' hX] at h2
  obtain ⟨-, -, h⟩ := h
  have h1 : ∃ x ∈ P V, ∃ y ∈ P W, Sg (P U) x y := by
    by_contra hc; push Not at hc
    exact h1 ⟨hUV, hUW, hc⟩
  have h2 : ∃ x ∈ P W, ∃ y ∈ P X, Sg (P U) x y := by
    by_contra hc; push Not at hc
    exact h2 ⟨hUW, hUX, hc⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := h1
  obtain ⟨y', hy', z, hz, hyz⟩ := h2
  refine h x hx z hz ?_
  have n1 := mem_not_mem hW hU hV hUV hx
  have n2 := mem_not_mem hW hU hW' hUW hy
  have n3 := mem_not_mem hW hU hW' hUW hy'
  have n4 := mem_not_mem hW hU hX hUX hz
  exact (hxy.trans n1 n2 n3 (hW.gap U hU W hW' hUW y hy y' hy')).trans n1 n3 n4 hyz

/-- **At most one of three blocks separates the other two** (a tree has no triangle): if `U`
separates `V` from `W` then `V` does not separate `U` from `W`. -/
theorem sep_asymm (hW : NCFam P 𝒲) {U V W : α} (hU : U ∈ 𝒲) (hV : V ∈ 𝒲) (hW' : W ∈ 𝒲)
    (h : Sep P U V W) : ¬ Sep P V U W := by
  intro h'
  obtain ⟨hUV, hUW, h⟩ := (sep_iff_all hW hU hV hW').mp h
  obtain ⟨hVU, hVW, h'⟩ := (sep_iff_all hW hV hU hW').mp h'
  obtain ⟨u0, hu0⟩ := hW.nonempty U hU
  obtain ⟨v0, hv0⟩ := hW.nonempty V hV
  obtain ⟨y0, hy0⟩ := hW.nonempty W hW'
  rcases cov hW hU hV hUV hu0 hv0 (mem_not_mem hW hU hW' hUW hy0)
      (mem_not_mem hW hV hW' hVW hy0) with h1 | h1
  · exact h v0 hv0 y0 hy0 h1
  · exact h' u0 hu0 y0 hy0 h1

/-- If two points are in a common gap of `V` while all points of a block `W` are in other gaps than
one of them, they are in a common gap of `W`. -/
theorem arc_free {V W : Finset ℕ} {x r : ℕ} (h : Sg V x r) (hw : ∀ w ∈ W, ¬ Sg V r w) :
    Sg W x r := by
  by_contra hne
  obtain ⟨⟨w1, hw1, a1⟩, ⟨w2, hw2, a2⟩⟩ := (not_sg_iff _ _ _).mp hne
  rcases h with h | h
  · apply hw w1 hw1
    left
    intro v hv hin
    exact h v hv (by simp only [← Set.Ioo_min_max, Set.mem_Ioo] at *; omega)
  · apply hw w2 hw2
    by_cases hxr : x ≤ r
    · by_cases hc : w2 < x
      · right
        intro v hv hout
        exact h v hv (by unfold Out at *; omega)
      · left
        intro v hv hin
        exact h v hv (by unfold Out at *; simp only [← Set.Ioo_min_max, Set.mem_Ioo] at *; omega)
    · by_cases hc : w2 < r
      · left
        intro v hv hin
        exact h v hv (by unfold Out at *; simp only [← Set.Ioo_min_max, Set.mem_Ioo] at *; omega)
      · right
        intro v hv hout
        exact h v hv (by unfold Out at *; omega)

/-- **Transitivity of separation** (along a path to a root): if `V` separates `W` from `R` and `W`
separates `X` from `R`, then `V` separates `X` from `R`. -/
theorem sep_trans (hW : NCFam P 𝒲) {V W X R : α} (hV : V ∈ 𝒲) (hW' : W ∈ 𝒲) (hX : X ∈ 𝒲)
    (hR : R ∈ 𝒲) (h1 : Sep P V W R) (h2 : Sep P W X R) : Sep P V X R := by
  have hVX : V ≠ X := fun e => sep_asymm hW hV hW' hR h1 (e ▸ h2)
  obtain ⟨hVW, hVR, h1'⟩ := (sep_iff_all hW hV hW' hR).mp h1
  obtain ⟨-, -, h2'⟩ := (sep_iff_all hW hW' hX hR).mp h2
  refine (sep_iff_all hW hV hX hR).mpr ⟨hVX, hVR, fun x hx r hr hs => ?_⟩
  obtain ⟨w, hw⟩ := hW.nonempty W hW'
  exact h2' x hx r hr (arc_free hs (fun w hw => fun hc => h1' w hw r hr hc.symm))

/-- **The elements between two others form a chain**: two blocks that both separate `D` from `R`
are equal or one separates the other from `R`. -/
theorem sep_chain (hW : NCFam P 𝒲) {K1 K2 D R : α} (h1 : K1 ∈ 𝒲) (h2 : K2 ∈ 𝒲) (hD : D ∈ 𝒲)
    (hR : R ∈ 𝒲) (s1 : Sep P K1 D R) (s2 : Sep P K2 D R) :
    K1 = K2 ∨ Sep P K1 K2 R ∨ Sep P K2 K1 R := by
  by_cases hK : K1 = K2
  · exact Or.inl hK
  right
  obtain ⟨hK1D, hK1R, s1'⟩ := (sep_iff_all hW h1 hD hR).mp s1
  obtain ⟨hK2D, hK2R, s2'⟩ := (sep_iff_all hW h2 hD hR).mp s2
  obtain ⟨d0, hd0⟩ := hW.nonempty D hD
  obtain ⟨y0, hy0⟩ := hW.nonempty K2 h2
  obtain ⟨k1, hk1⟩ := hW.nonempty K1 h1
  have n1 := mem_not_mem hW h1 hD hK1D hd0
  have n2 := mem_not_mem hW h2 hD hK2D hd0
  rcases cov hW h1 h2 hK hk1 hy0 n1 n2 with c | c
  · left
    refine (sep_iff_all hW h1 h2 hR).mpr ⟨hK, hK1R, fun x hx r hr hs => ?_⟩
    have a1 := mem_not_mem hW h1 h2 hK hx
    have a2 := mem_not_mem hW h1 hD hK1D hd0
    have a3 := mem_not_mem hW h1 hR hK1R hr
    have a4 := mem_not_mem hW h1 h2 hK hy0
    exact s1' d0 hd0 r hr
      ((c.symm.trans a2 a4 a1 (hW.gap K1 h1 K2 h2 hK y0 hy0 x hx)).trans a2 a1 a3 hs)
  · right
    refine (sep_iff_all hW h2 h1 hR).mpr ⟨(Ne.symm hK), hK2R, fun x hx r hr hs => ?_⟩
    have a1 := mem_not_mem hW h2 h1 (Ne.symm hK) hx
    have a2 := mem_not_mem hW h2 hD hK2D hd0
    have a3 := mem_not_mem hW h2 hR hK2R hr
    have a4 := mem_not_mem hW h2 h1 (Ne.symm hK) hk1
    exact s2' d0 hd0 r hr
      ((c.symm.trans a2 a4 a1 (hW.gap K2 h2 K1 h1 (Ne.symm hK) k1 hk1 x hx)).trans a2 a1 a3 hs)

end Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner

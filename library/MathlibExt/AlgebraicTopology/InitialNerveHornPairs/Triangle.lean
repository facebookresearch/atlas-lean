/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.InitialNerveHornPairs.NerveBase

/-!
# Cancellation of cocartesian edges over a nerve

To solve the lifting problem for 12, prepend vertex 0 and attach the
faces containing 0 on proper subsets of the tail. The two last horns
have first edges 02 and 01.
-/

open CategoryTheory Opposite SSet SSet.stdSimplex
open scoped Simplicial

universe u v w

namespace MathlibExt.AlgebraicTopology.CategoricalCocartesianSections

namespace Triangle

private lemma glue {X Y Z E B : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) [Mono f] [Mono g]
    (cover : ∀ (m : ℕ) (z : Z _⦋m⦌), z ∈ Set.range (f.app _) ∨ z ∈ Set.range (g.app _))
    (a : X ⟶ E) (b : Y ⟶ E) (p : E ⟶ B) (q : Z ⟶ B)
    (ha : a ≫ p = f ≫ q) (hb : b ≫ p = g ≫ q)
    (h : ∀ (m : ℕ) (x : X _⦋m⦌) (y : Y _⦋m⦌),
      f.app _ x = g.app _ y → a.app _ x = b.app _ y) :
    ∃ c : Z ⟶ E, f ≫ c = a ∧ g ≫ c = b ∧ c ≫ p = q := by
  have aux (m : SimplexCategoryᵒᵖ) (z : Z.obj m) :
      ∃ e : E.obj m, (∀ x, f.app m x = z → a.app m x = e) ∧
        (∀ y, g.app m y = z → b.app m y = e) := by
    obtain ⟨⟨d⟩⟩ := m
    rcases cover d z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨a.app _ x, fun t ht => congrArg (a.app _) (injective_of_mono (f.app _) ht),
        fun y hy => (h d x y hy.symm).symm⟩
    · exact ⟨b.app _ y, fun x hx => h d x y hx,
        fun t ht => congrArg (b.app _) (injective_of_mono (g.app _) ht)⟩
  choose c hc using aux
  have cf (m) (x) := ((hc m (f.app m x)).1 x rfl).symm
  have cg (m) (y) := ((hc m (g.app m y)).2 y rfl).symm
  let l : Z ⟶ E :=
    { app m := ↾(c m)
      naturality := by
        rintro ⟨⟨m⟩⟩ k i
        ext z
        change c k (Z.map i z) = E.map i (c _ z)
        rcases cover m z with ⟨x, rfl⟩ | ⟨y, rfl⟩
        · rw [← f.naturality_apply, cf, cf, a.naturality_apply]
        · rw [← g.naturality_apply, cg, cg, b.naturality_apply] }
  refine ⟨l, ?_, ?_, ?_⟩
  · ext m x
    exact cf m x
  · ext m y
    exact cg m y
  · ext ⟨⟨m⟩⟩ z
    change p.app _ (c _ z) = q.app _ z
    rcases cover m z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · rw [cf]
      exact ConcreteCategory.congr_hom (congr_app ha _) x
    · rw [cg]
      exact ConcreteCategory.congr_hom (congr_app hb _) y

variable {n : ℕ}

private abbrev tail (n : ℕ) : (Δ[n + 3] : SSet.{u}).Subcomplex :=
  ⨆ i : {i : Fin (n + 4) // 2 ≤ i.val}, face {i.val}ᶜ

private lemma tail_mem {m : ℕ} (x : (Δ[n + 3] : SSet.{u}) _⦋m⦌) :
    x ∈ (tail n).obj _ ↔ ∃ j : Fin (n + 4), 2 ≤ j.val ∧ ∀ i, x i ≠ j := by
  simp [tail]

private lemma tail_le (S : Finset (Fin (n + 4))) :
    face.{u} S ≤ tail n ↔ ∃ j : Fin (n + 4), 2 ≤ j.val ∧ j ∉ S := by
  have : Nonempty {i : Fin (n + 4) // 2 ≤ i.val} := ⟨⟨⟨2, by omega⟩, le_rfl⟩⟩
  rw [tail, SSet.stdSimplex.face_le_iSup_iff]
  simp [face_le_face_iff, Finset.subset_iff]

private abbrev firstThree (n : ℕ) : (Δ[n + 3] : SSet.{u}).Subcomplex :=
  face (Finset.univ.filter fun i => i.val < 3)

private abbrev initial (n : ℕ) := (tail.{u} n ⊓ face {0}ᶜ) ⊔ firstThree n

private lemma initial_le (n : ℕ) : initial.{u} n ≤ tail n := by
  apply sup_le inf_le_left
  rw [firstThree, tail_le]
  exact ⟨⟨3, by omega⟩, by simp⟩

private lemma attach (n : ℕ) :
    innerAnodyneExtensions (Subcomplex.homOfLE (initial_le.{u} n)) := by
  apply innerAnodyneExtensions_of_face_pairs _ 1
  intro S h h'
  simp only [initial, firstThree, face_le_sup_iff, le_inf_iff, face_le_face_iff, tail_le,
    Finset.subset_iff, Finset.mem_compl, Finset.mem_singleton,
    Finset.mem_filter, Finset.mem_univ, true_and] at h h' ⊢
  have h₀ : 0 ∈ S := by
    by_contra hn
    exact h' (.inl ⟨h, fun i hi he => hn (he ▸ hi)⟩)
  obtain ⟨l, hl, hl'⟩ : ∃ l ∈ S, 3 ≤ l.val := by
    by_contra! hs
    exact h' (.inr hs)
  obtain ⟨j, hj, hj'⟩ := h
  have h1 : (1 : Fin (n + 3 + 1)).val = 1 := by simp
  refine ⟨⟨0, h₀, by simp⟩, ⟨l, hl, by omega⟩, ⟨j, hj, ?_⟩, ?_⟩
  · simp [hj', show j ≠ 1 by omega]
  · rintro (⟨_, h⟩ | h)
    · have ha := h (show (0 : Fin (n + 4)) ∈ S.erase 1 by simp [h₀])
      simp at ha
    · have ha := h (Finset.mem_erase.mpr ⟨show l ≠ 1 by omega, hl⟩)
      exact hl'.not_gt ha

private instance monoTri : Mono (firstTriangle.{u} n) := by
  rw [NatTrans.mono_iff_mono_app]
  rintro ⟨⟨m⟩⟩
  rw [mono_iff_injective]
  intro x y h
  apply stdSimplex.ext
  intro i
  exact Fin.ext (congrArg (fun z : Δ[n + 3] _⦋m⦌ => (z i).val) h)

private lemma tri_range (n : ℕ) : Subcomplex.range (firstTriangle.{u} n) = firstThree n := by
  ext ⟨⟨m⟩⟩ x
  change (∃ y, (firstTriangle n).app _ y = x) ↔ x ∈ (firstThree n).obj _
  simp only [firstThree, mem_face_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, rfl⟩ i
    exact (y i).isLt
  · intro h
    let y : Fin (m + 1) →o Fin 3 := ⟨fun i => ⟨(x i).val, h i⟩, fun _ _ h => monotone_apply x h⟩
    exact ⟨objMk y, stdSimplex.ext _ _ fun i => Fin.ext rfl⟩

private lemma horn_range (k : Fin (n + 4)) (hk : k.val ≤ 1) :
    Subcomplex.range (Λ[n + 2, 0].ι ≫ stdSimplex.{u}.δ k) = tail n ⊓ face {k}ᶜ := by
  have h (i : Fin (n + 3)) (hi : i ≠ 0) : k.succAbove i = i.succ := by
    have hi' : i.val ≠ 0 := fun he => hi (Fin.ext he)
    exact Fin.succAbove_of_le_castSucc k i (show k.val ≤ i.val by omega)
  ext ⟨⟨m⟩⟩ x
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨i, hi, hx⟩ := (mem_horn_iff_notMem_range _ _).mp y.property
    have hi' : i.val ≠ 0 := fun he => hi (Fin.ext he)
    refine ⟨(tail_mem _).mpr ⟨i.succ, by change 2 ≤ i.val + 1; omega, ?_⟩, ?_⟩
    · intro j he
      rw [← h i hi] at he
      exact hx ⟨j, Fin.succAbove_right_injective (p := k) (a₁ := y.val j) he⟩
    · rw [← range_δ]
      exact ⟨y.val, rfl⟩
  · rintro ⟨hy, hx⟩
    rw [← range_δ] at hx
    obtain ⟨y, rfl⟩ := hx
    obtain ⟨j, hj, hy⟩ := (tail_mem _).mp hy
    obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero (i := j) (by rintro rfl; exact absurd hj (by simp))
    have hi : i ≠ 0 := by rintro rfl; exact absurd hj (by simp)
    refine ⟨⟨y, (mem_horn_iff_notMem_range _ _).mpr ⟨i, hi, ?_⟩⟩, rfl⟩
    rintro ⟨l, rfl⟩
    exact hy l (h _ hi)

private lemma tri_edge (k : Fin 3) (hk : k.val ≤ 1) :
    stdSimplex.δ k ≫ firstTriangle.{u} n =
      firstEdge n ≫ stdSimplex.δ (⟨k.val, by omega⟩ : Fin (n + 4)) := by
  change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  ext i
  fin_cases k <;> fin_cases i <;> rfl

private lemma tri_edge₂ (n : ℕ) :
    stdSimplex.δ 2 ≫ firstTriangle.{u} n = firstEdge (n + 1) := by
  change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _
  rw [← Functor.map_comp]
  congr 1
  ext i
  fin_cases i <;> rfl

private lemma triangle_intersection {m : ℕ} (x : (Λ[n + 2, 0] : SSet.{u}) _⦋m⦌)
    (y : Δ[2] _⦋m⦌)
    (h : (stdSimplex.δ 0).app _ x.val = (firstTriangle n).app _ y)
    (j : Δ[1] ⟶ (Λ[n + 2, 0] : SSet.{u})) (hj : j ≫ Λ[n + 2, 0].ι = firstEdge n) :
    ∃ z : Δ[1] _⦋m⦌, j.app _ z = x ∧ (stdSimplex.δ 0).app _ z = y := by
  have hy : y ∈ (Subcomplex.range (stdSimplex.δ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[2])).obj _ := by
    rw [range_δ, mem_face_iff]
    intro i
    simp only [Finset.mem_compl, Finset.mem_singleton]
    intro h0
    have hz : Fin.succAbove (0 : Fin (n + 4)) (x.val i) = 0 := by
      apply Fin.ext
      have hv := congrArg Fin.val h0
      exact (congrArg (fun a : Δ[n + 3] _⦋m⦌ => (a i).val) h).trans hv
    exact Fin.succAbove_ne _ _ hz
  obtain ⟨z, rfl⟩ := hy
  refine ⟨z, ?_, rfl⟩
  apply injective_of_mono ((Λ[n + 2, 0].ι ≫ stdSimplex.{u}.δ 0).app (op ⦋m⦌))
  have he : stdSimplex.δ 0 ≫ firstTriangle.{u} n = firstEdge n ≫ stdSimplex.δ 0 :=
    tri_edge 0 (by decide)
  have hh := ConcreteCategory.congr_hom (congr_app (show
    j ≫ Λ[n + 2, 0].ι ≫ stdSimplex.δ 0 = stdSimplex.δ 0 ≫ firstTriangle n by
      rw [← Category.assoc, hj, he]) _) z
  exact hh.trans h.symm

private lemma initial_extension {E B : SSet.{u}} (p : E ⟶ B) [InnerFibration p]
    (t : Δ[2] ⟶ E) (a : (Λ[n + 2, 0] : SSet.{u}) ⟶ E) (q : Δ[n + 3] ⟶ B)
    (j : Δ[1] ⟶ (Λ[n + 2, 0] : SSet.{u})) (hj : j ≫ Λ[n + 2, 0].ι = firstEdge n)
    (he : j ≫ a = stdSimplex.δ 0 ≫ t)
    (ha : a ≫ p = Λ[n + 2, 0].ι ≫ stdSimplex.δ 0 ≫ q)
    (ht : t ≫ p = firstTriangle n ≫ q) :
    ∃ g : (tail n).toSSet ⟶ E, g ≫ p = (tail n).ι ≫ q ∧
      (∀ (m : ℕ) (x : (Λ[n + 2, 0] : SSet.{u}) _⦋m⦌) h,
        g.app _ ⟨(stdSimplex.δ 0).app _ x.val, h⟩ = a.app _ x) ∧
      (∀ (m : ℕ) (x : Δ[2] _⦋m⦌) h,
        g.app _ ⟨(firstTriangle n).app _ x, h⟩ = t.app _ x) := by
  have hu : Subcomplex.range (Λ[n + 2, 0].ι ≫ stdSimplex.{u}.δ 0) ⊔
      Subcomplex.range (firstTriangle n) = initial n := by
    rw [horn_range 0 (by simp), tri_range]
  let f := Subcomplex.lift _ (le_sup_left.trans hu.le)
  let r := Subcomplex.lift _ (le_sup_right.trans hu.le)
  have : Mono f := mono_of_mono_fac (Subcomplex.lift_ι _ (le_sup_left.trans hu.le))
  have : Mono r := mono_of_mono_fac (Subcomplex.lift_ι _ (le_sup_right.trans hu.le))
  have cover (m) (z : (initial n : SSet.{u}) _⦋m⦌) :
      z ∈ Set.range (f.app _) ∨ z ∈ Set.range (r.app _) := by
    rcases hu.ge _ z.property with ⟨x, hx⟩ | ⟨y, hy⟩
    · exact Or.inl ⟨x, Subtype.ext hx⟩
    · exact Or.inr ⟨y, Subtype.ext hy⟩
  obtain ⟨c, hc, hct, hcp⟩ := glue f r cover a t p ((initial n).ι ≫ q) ha ht (by
    intro m x y h
    have hv := congrArg Subtype.val h
    obtain ⟨z, rfl, rfl⟩ := triangle_intersection x y hv j hj
    exact ConcreteCategory.congr_hom (congr_app he _) z)
  have : HasLiftingProperty (Subcomplex.homOfLE (initial_le.{u} n)) p :=
    attach n p (mem_innerFibrations _)
  have l : CommSq c (Subcomplex.homOfLE (initial_le n)) p ((tail n).ι ≫ q) := ⟨hcp⟩
  refine ⟨l.lift, l.fac_right, ?_, ?_⟩
  · intro m x _
    exact ConcreteCategory.congr_hom (congr_app
      ((congrArg (f ≫ ·) l.fac_left).trans hc) _) x
  · intro m x _
    exact ConcreteCategory.congr_hom (congr_app
      ((congrArg (r ≫ ·) l.fac_left).trans hct) _) x

private lemma firstEdge_range (n : ℕ) :
    Subcomplex.range (firstEdge.{u} n) ≤ Λ[n + 2, 0] := by
  rintro ⟨⟨m⟩⟩ _ ⟨x, rfl⟩
  rw [mem_horn_iff_notMem_range]
  refine ⟨⟨2, by omega⟩, by simp, ?_⟩
  rintro ⟨i, hi⟩
  change (QuasicategoricalModels.edgeInclusion (0 : Fin (n + 3)) 1
    (Fin.zero_le _)).toOrderHom (x i) = _ at hi
  generalize x i = j at hi
  fin_cases j
  · exact absurd (congrArg Fin.val hi) (by change ¬(0 = (2 : ℕ)); decide)
  · have hv : (1 : Fin (n + 3)).val = 2 := congrArg Fin.val hi
    simp at hv

private lemma fill_outer {E B : SSet.{u}} (p : E ⟶ B) (t : Δ[1] ⟶ E)
    (ht : IsCocartesianEdge p (SSet.yonedaEquiv t))
    (a : (Λ[n + 2, 0] : SSet.{u}) ⟶ E) (b : Δ[n + 2] ⟶ B)
    (ha : a ≫ p = Λ[n + 2, 0].ι ≫ b)
    (h : Subcomplex.lift _ (firstEdge_range n) ≫ a = t) :
    ∃ f : Δ[n + 2] ⟶ E, Λ[n + 2, 0].ι ≫ f = a ∧ f ≫ p = b :=
  ht n a b _ (Subcomplex.lift_ι _ (firstEdge_range n)) (by rw [h, Equiv.symm_apply_apply]) ha

private lemma final_horn (n : ℕ) :
    tail.{u} n ⊔ Subcomplex.range (stdSimplex.δ (1 : Fin (n + 4))) = Λ[n + 3, 0] := by
  rw [range_δ]
  ext ⟨⟨m⟩⟩ x
  simp only [Subfunctor.max_obj, Set.mem_union, tail_mem, mem_face_iff, Finset.mem_compl,
    Finset.mem_singleton, mem_horn_iff_notMem_range, Set.mem_range, not_exists]
  constructor
  · rintro (⟨i, hi, hx⟩ | hx)
    · exact ⟨i, by rintro rfl; simp at hi, hx⟩
    · exact ⟨1, by simp, hx⟩
  · rintro ⟨i, hi, hx⟩
    by_cases hi' : 2 ≤ i.val
    · exact Or.inl ⟨i, hi', hx⟩
    · have : i = 1 := by
        have hi₀ : i.val ≠ 0 := fun e => hi (Fin.ext e)
        apply Fin.ext
        simp
        omega
      exact Or.inr (this ▸ hx)

private lemma attach_last {E B : SSet.{u}} (p : E ⟶ B)
    (g : (tail n).toSSet ⟶ E) (q : Δ[n + 3] ⟶ B)
    (hg : g ≫ p = (tail n).ι ≫ q)
    (t : Δ[2] ⟶ E)
    (hgt : ∀ (m : ℕ) (x : Δ[2] _⦋m⦌) h,
        g.app _ ⟨(firstTriangle n).app _ x, h⟩ = t.app _ x)
    (h₀₂ : IsCocartesianEdge p (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ t)))
    (h₀₁ : IsCocartesianEdge p (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ t))) :
    ∃ f : Δ[n + 3] ⟶ E, f ≫ p = q ∧ (tail n).ι ≫ f = g := by
  have hr : Subcomplex.range (Λ[n + 2, 0].ι ≫ stdSimplex.{u}.δ 1) ≤ tail n :=
    (horn_range 1 (by simp)).le.trans inf_le_left
  let a := Subcomplex.lift _ hr
  have h₁ : Subcomplex.lift _ (firstEdge_range n) ≫ a ≫ g = stdSimplex.δ 1 ≫ t := by
    ext ⟨⟨m⟩⟩ x
    have h' : stdSimplex.δ 1 ≫ firstTriangle.{u} n = firstEdge n ≫ stdSimplex.δ 1 :=
      tri_edge 1 (by decide)
    have he := ConcreteCategory.congr_hom (congr_app h' _) x
    have hmem : (firstTriangle n).app _ ((stdSimplex.δ 1).app _ x) ∈ (tail n).obj _ := by
      rw [show (firstTriangle n).app _ ((stdSimplex.δ 1).app _ x) = _ from he]
      exact (a.app _ ((Subcomplex.lift _ (firstEdge_range n)).app _ x)).property
    exact (congrArg (fun u => g.app _ u) (Subtype.ext he.symm)).trans (hgt m _ hmem)
  obtain ⟨b, hb, hbp⟩ := fill_outer p _ h₀₂ (a ≫ g) (stdSimplex.δ 1 ≫ q)
    (by rw [Category.assoc, hg]; rfl) h₁
  let i := Subcomplex.homOfLE (le_sup_left.trans (final_horn.{u} n).le)
  let j := Subcomplex.lift _ (le_sup_right.trans (final_horn.{u} n).le)
  have : Mono j := mono_of_mono_fac (Subcomplex.lift_ι _ (le_sup_right.trans (final_horn.{u} n).le))
  have cover (m) (z : (Λ[n + 3, 0] : SSet.{u}) _⦋m⦌) :
      z ∈ Set.range (i.app _) ∨ z ∈ Set.range (j.app _) := by
    rcases (final_horn n).ge _ z.property with hz | ⟨y, hy⟩
    · exact Or.inl ⟨⟨z.val, hz⟩, rfl⟩
    · exact Or.inr ⟨y, Subtype.ext hy⟩
  obtain ⟨l, hl, _, hlp⟩ := glue i j cover g b p (Λ[n + 3, 0].ι ≫ q) hg hbp (by
    intro m x y h
    have hv : x.val = (stdSimplex.δ 1).app _ y := congrArg Subtype.val h
    have hmem : (stdSimplex.δ 1).app _ y ∈ (tail n ⊓ face {1}ᶜ).obj _ := by
      refine ⟨hv ▸ x.property, ?_⟩
      rw [← range_δ]
      exact ⟨y, rfl⟩
    rw [← horn_range 1 (by simp)] at hmem
    obtain ⟨z, hz⟩ := hmem
    have hy : z.val = y :=
      injective_of_mono ((stdSimplex.{u}.δ (1 : Fin (n + 4))).app (op ⦋m⦌)) hz
    subst y
    obtain rfl : a.app _ z = x := Subtype.ext (hz.trans hv.symm)
    exact (ConcreteCategory.congr_hom (congr_app hb _) z).symm)
  have h₂ : Subcomplex.lift _ (firstEdge_range (n + 1)) ≫ l = stdSimplex.δ 2 ≫ t := by
    ext ⟨⟨m⟩⟩ x
    have hx : (firstTriangle n).app _ ((stdSimplex.δ 2).app _ x) ∈ (tail n).obj _ :=
      initial_le n _ (Or.inr ((tri_range n).le _ ⟨_, rfl⟩))
    have he := ConcreteCategory.congr_hom (congr_app (tri_edge₂ n) _) x
    have hi := ConcreteCategory.congr_hom (congr_app hl _) ⟨_, hx⟩
    exact (congrArg (fun u => l.app _ u) (Subtype.ext he.symm)).trans
      (hi.trans (hgt m _ hx))
  obtain ⟨f, hf, hfp⟩ := fill_outer p _ h₀₁ l q hlp h₂
  exact ⟨f, hfp, (congrArg (i ≫ ·) hf).trans hl⟩

end Triangle

/-- In a triangle of an inner fibration over a universe lift of an ordinary
nerve, if the edges 01 and 02 are cocartesian, then so is the edge 12. -/
public theorem isCocartesianEdge_cancel {C : Type u} [Category.{v} C]
    {E : SSet.{max w v u}} (p : E ⟶ SSet.uliftFunctor.{w}.obj (nerve C))
    [InnerFibration p] (t : Δ[2] ⟶ E)
    (h₀₁ : IsCocartesianEdge p (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ t)))
    (h₀₂ : IsCocartesianEdge p (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ t))) :
    IsCocartesianEdge p (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ t)) := by
  intro n a b j hj he hp
  rw [Equiv.symm_apply_apply] at he
  obtain ⟨q, hq, ht⟩ := prepend_triangle b (t ≫ p) (by
    rw [← Category.assoc, ← he, Category.assoc, hp, ← Category.assoc, hj])
  obtain ⟨g, hg, hga, hgt⟩ := Triangle.initial_extension p t a q j hj he (by rw [hq, hp]) ht.symm
  obtain ⟨f, hf, hfg⟩ := Triangle.attach_last p g q hg t hgt h₀₂ h₀₁
  refine ⟨stdSimplex.δ 0 ≫ f, ?_, by rw [Category.assoc, hf, hq]⟩
  ext ⟨⟨m⟩⟩ x
  have hx := (Triangle.horn_range.{max w v u} (n := n) 0 (by simp)).le _ ⟨x, rfl⟩
  have he' := ConcreteCategory.congr_hom (congr_app hfg _) ⟨_, hx.1⟩
  exact he'.trans (hga m x hx.1)

end MathlibExt.AlgebraicTopology.CategoricalCocartesianSections

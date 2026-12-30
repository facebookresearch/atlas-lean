/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.ModelTheory.WilkiesConjecture.Internal.DimensionDescent

/-!
# Approximation on regular systems and rank bounds
-/

@[expose] public section

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open Set

noncomputable section

variable {m n d : ℕ}

-- The block of the first `n` coordinates: the first component of the inverse of Mathlib's
-- `Fin.appendEquiv`.
abbrev front (n m : ℕ) (z : Vec (n + m)) : Vec n := ((Fin.appendEquiv n m).symm z).1

-- The block of the last `m` coordinates: the second component of the inverse of Mathlib's
-- `Fin.appendEquiv`.
abbrev back (n m : ℕ) (z : Vec (n + m)) : Vec m := ((Fin.appendEquiv n m).symm z).2

-- The first block of a concatenation is the first tuple (Mathlib's `Fin.append_left`).
@[simp] theorem front_append (x : Vec n) (y : Vec m) : front n m (Fin.append x y) = x :=
  funext fun _ => Fin.append_left _ _ _

-- The last block of a concatenation is the last tuple (Mathlib's `Fin.append_right`).
@[simp] theorem back_append (x : Vec n) (y : Vec m) : back n m (Fin.append x y) = y :=
  funext fun _ => Fin.append_right _ _ _

-- Concatenating the two blocks recovers the tuple (Mathlib's `Fin.append_castAdd_natAdd`).
@[simp] theorem append_blocks (z : Vec (n + m)) : Fin.append (front n m z) (back n m z) = z :=
  Fin.append_castAdd_natAdd

-- A concatenation vanishes exactly when both blocks vanish.
theorem append_eq_zero {x : Vec n} {y : Vec m} : Fin.append x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    exact ⟨funext fun j => (Fin.append_left x y j).symm.trans (congrFun h _),
      funext fun j => (Fin.append_right x y j).symm.trans (congrFun h _)⟩
  · rintro ⟨rfl, rfl⟩
    funext j; cases j using Fin.addCases <;> simp

-- Coordinate substitutions do not increase the degree bound.
theorem Cost.reindex {p : Vec n → ℝ} (hp : Cost Finset.univ d p) (π : Fin n → Fin m) :
    Cost Finset.univ d (fun z => p (z ∘ π)) := by
  induction hp with
  | const => exact .const _
  | proj i => exact .proj (π i)
  | @exp i _ => exact .exp (Finset.mem_univ (π i))
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh
  | mono _ h ih => exact ih.mono h

-- Fixing a leading block of parameters preserves a degree bound.
private theorem Cost.slice {p : Vec (n + m) → ℝ} (hp : Cost Finset.univ d p) (x : Vec n) :
    Cost Finset.univ d (p ∘ Fin.append x) := by
  induction hp with
  | const => exact .const _
  | proj i =>
    cases i using Fin.addCases with
    | left i => simp only [Function.comp_def, Fin.append_left]; exact .constant _
    | right j => simp only [Function.comp_def, Fin.append_right]; exact .proj _
  | @exp i _ =>
    cases i using Fin.addCases with
    | left i => simp only [Function.comp_def, Fin.append_left]; exact .constant _
    | right j => simp only [Function.comp_def, Fin.append_right]; exact .exp (Finset.mem_univ _)
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh
  | mono _ h ih => exact ih.mono h

-- Inserting a fixed leading block is differentiable.
private theorem append_diff (x : Vec n) : Differentiable ℝ (Fin.append x : Vec m → Vec
    (n + m)) := by
  apply differentiable_pi.mpr
  intro j
  cases j using Fin.addCases with
  | left i => simp only [Fin.append_left]; exact differentiable_const _
  | right i => simp only [Fin.append_right]; exact differentiable_apply _

-- Inserting a fixed leading block has derivative given by inserting zeros.
private theorem append_deriv (x : Vec n) (y v : Vec m) :
    fderiv ℝ (Fin.append x) y v = Fin.append (0 : Vec n) v := by
  funext i
  rw [← fderiv_coord (append_diff x)]
  cases i using Fin.addCases with
  | left i => simp only [Fin.append_left, fderiv_const_apply, zero_apply, Pi.zero_apply]
  | right i =>
    simp only [Fin.append_right]
    rw [(hasFDerivAt_apply i y (𝕜 := ℝ)).fderiv]; rfl

-- For a differentiable function, the derivative of a slice in a coordinate direction agrees with
-- the ambient derivative.
private theorem slice_deriv {p : Vec (n + m) → ℝ} (hp : Differentiable ℝ p) (x : Vec n)
    (y : Vec m) (j : Fin m) :
    fderiv ℝ (p ∘ Fin.append x) y (Pi.single j 1) =
      fderiv ℝ p (Fin.append x y) (Pi.single (Fin.natAdd n j) 1) := by
  rw [((hp _).hasFDerivAt.comp y (append_diff x y).hasFDerivAt).fderiv]
  change fderiv ℝ p _ (fderiv ℝ (Fin.append x) y _) = _
  rw [append_deriv]
  congr 1
  funext i
  cases i using Fin.addCases with
  | left i =>
    have h : Fin.castAdd m i ≠ Fin.natAdd n j := by
      intro he; have := congrArg Fin.val he; simp at this; omega
    simp [Fin.append_left, h]
  | right i => simp [Fin.append_right, Pi.single_apply]

-- The system obtained by keeping the parameter block as the initial outputs.
def squareSystem (F : Vec (n + m) → Vec m) (z : Vec (n + m)) := Fin.append (front n m z) (F z)

-- Adjoining the parameters as outputs preserves the stated degree bound if it is positive.
theorem square_cost {F : Vec (n + m) → Vec m} (h : ∀ j, Cost Finset.univ d (fun z => F z j))
    (hd : 1 ≤ d) (i : Fin (n + m)) : Cost Finset.univ d (fun z => squareSystem F z i) := by
  cases i using Fin.addCases with
  | left i => simp only [squareSystem, Fin.append_left]; exact (Cost.proj _).mono hd
  | right i => simp only [squareSystem, Fin.append_right]; exact h i

-- For a system of bounded degree, an invertible derivative in the last block gives an invertible
-- derivative of the square system.
theorem square_regular {F : Vec (n + m) → Vec m} (h : ∀ j, Cost Finset.univ d (fun z => F z j))
    (x : Vec n) (y : Vec m) (hr : (fderiv ℝ (F ∘ Fin.append x) y).det ≠ 0) :
    detJac (squareSystem F) (Fin.append x y) ≠ 0 := by
  have hD : Differentiable ℝ F := differentiable_pi.mpr fun j => (h j).diff
  have hS : Differentiable ℝ (squareSystem F) := differentiable_pi.mpr fun j =>
    (square_cost (fun i => (h i).mono (le_max_right 1 d)) (le_max_left _ _) j).diff
  rw [detJac_eq, det_ne_iff]
  intro v hv
  have h₀ : front n m v = 0 := by
    funext j
    have h' := congrFun hv (Fin.castAdd m j)
    rw [← fderiv_coord hS] at h'
    simp only [squareSystem, Fin.append_left, front, Fin.appendEquiv_symm_apply] at h'
    rw [(hasFDerivAt_apply _ _ (𝕜 := ℝ)).fderiv] at h'
    exact h'
  have hv' : Fin.append (0 : Vec n) (back n m v) = v := by rw [← h₀, append_blocks]
  have h₁ : back n m v = 0 := by
    apply (det_ne_iff _).mp hr
    rw [((hD _).hasFDerivAt.comp y (append_diff x y).hasFDerivAt).fderiv]
    change fderiv ℝ F _ (fderiv ℝ (Fin.append x) y (back n m v)) = 0
    rw [append_deriv, hv']
    funext j
    have h' := congrFun hv (Fin.natAdd n j)
    rw [← fderiv_coord hS] at h'
    simp only [squareSystem, Fin.append_right, Pi.zero_apply] at h'
    rw [← fderiv_coord hD]; exact h'
  exact hv'.symm.trans (append_eq_zero.mpr ⟨rfl, h₁⟩)

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open MathlibExt.ModelTheory.WilkiesConjectureWanted.WilkiesConjecture
open Set Topology

noncomputable section

variable {n m k e : ℕ} {X Y A : Set (Vec (n + 1))} {x : Vec (n + 1)}

-- Connected subsets of `Y` through `x` that fix all but the first coordinate stay in `U`.
private def Confined (Y : Set (Vec (n + 1))) (x : Vec (n + 1)) (U : Set (Vec (n + 1))) :=
  ∀ T ⊆ Y, IsPreconnected T → x ∈ T → (∀ z ∈ T, drop z = drop x) → T ⊆ U

private theorem ray_block (hx : x ∈ transPart X) {a b : ℝ} (hab : a < b)
    (hh : x 0 = a ∨ x 0 = b) : ∃ t ∈ Icc a b, prepend t (drop x) ∉ X := by
  by_contra! h
  let f := fun t => prepend t (drop x)
  have hf : Continuous f := Continuous.finCons continuous_id continuous_const
  have he : f (x 0) = x := Fin.cons_self_tail x
  have h₁ : x 0 ∈ Icc a b := by rcases hh with h₁ | h₁ <;> rw [h₁] <;> simp [hab.le]
  have hs : f '' Icc a b ⊆ X := image_subset_iff.mpr h
  have hfix : ∀ z ∈ f '' Icc a b, ∀ j, j ≠ 0 → z j = x j := by
    rintro _ ⟨t, -, rfl⟩ j hj
    cases j using Fin.cases with
    | zero => exact (hj rfl).elim
    | succ i => exact Fin.cons_succ _ _ _
  have hz := coordinate_fibre 0 (isPreconnected_Icc.image f hf.continuousOn) hs
    ⟨_, h₁, he⟩ hx hfix
  have ha : f a = x := hz (mem_image_of_mem _ (left_mem_Icc.mpr hab.le))
  have hb : f b = x := hz (mem_image_of_mem _ (right_mem_Icc.mpr hab.le))
  exact hab.ne (congrFun (ha.trans hb.symm) 0)

private theorem controls (hx : x ∈ transPart X) {U : Set (Vec (n + 1))} (hu : IsOpen U)
    (hxu : x ∈ U) : ∃ l r : Vec (n + 1), l ∉ X ∧ r ∉ X ∧
      ∀ Y : Set (Vec (n + 1)), l ∉ Y → r ∉ Y → Confined Y x U := by
  let f := fun t => prepend t (drop x)
  have hf : Continuous f := Continuous.finCons continuous_id continuous_const
  have he : f (x 0) = x := Fin.cons_self_tail _
  have hn : f ⁻¹' U ∈ 𝓝 (x 0) := hf.continuousAt (hu.mem_nhds (he.symm ▸ hxu))
  obtain ⟨a, b, ⟨ha, hb⟩, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn
  obtain ⟨l, hl, hlx⟩ := ray_block hx ha (Or.inr rfl)
  obtain ⟨r, hr, hrx⟩ := ray_block hx hb (Or.inl rfl)
  refine ⟨f l, f r, hlx, hrx, fun Y hly hry T ht hc hxt hd z hz => ?_⟩
  have hft : ∀ w ∈ T, f (w 0) = w := by
    intro w hw; unfold f; rw [← hd w hw]; exact Fin.cons_self_tail _
  have hgap : ∀ t ∈ uIcc (x 0) (z 0), f t ∈ Y := by
    intro t h
    obtain ⟨w, hw, rfl⟩ := (hc.image _ (continuous_apply 0).continuousOn).ordConnected.uIcc_subset
      (mem_image_of_mem _ hxt) (mem_image_of_mem _ hz) h
    exact (hft w hw).symm ▸ ht hw
  have h₀ : z 0 ∈ Ioo a b := by
    constructor
    · by_contra! hn
      exact hly (hgap l (mem_uIcc.mpr (Or.inr ⟨hn.trans hl.1, hl.2⟩)))
    · by_contra! hn
      exact hry (hgap r (mem_uIcc.mpr (Or.inl ⟨hr.1, hr.2.trans hn⟩)))
  have hzu : f (z 0) ∈ U := hs h₀
  rwa [hft z hz] at hzu

-- A finite sample of the transcendental part lies in a set of the exact format whose preconnected
-- vertical subsets through the sample points stay in prescribed open neighbourhoods.
private theorem SampleFormat.confine (h : SampleFormat X m k e) (ha : A ⊆ transPart X)
    (hf : A.Finite)
    {U : Vec (n + 1) → Set (Vec (n + 1))} (ho : ∀ x ∈ A, IsOpen (U x))
    (hu : ∀ x ∈ A, x ∈ U x) :
    ∃ Y, Format Y m k e ∧ A ⊆ Y ∧ ∀ x ∈ A, Confined Y x (U x) := by
  classical
  choose! l r hl hr hs using fun x hx => controls (ha hx) (ho x hx) (hu x hx)
  obtain ⟨Y, hY, he⟩ := h _ (hf.union ((hf.image l).union (hf.image r)))
  refine ⟨Y, hY, fun x hx => (he x (Or.inl hx)).mp (ha hx).1, fun x hx => hs x hx Y ?_ ?_⟩
  · exact fun h' => hl x hx ((he _ (Or.inr (Or.inl (mem_image_of_mem _ hx)))).mpr h')
  · exact fun h' => hr x hx ((he _ (Or.inr (Or.inr (mem_image_of_mem _ hx)))).mpr h')

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open MathlibExt.ModelTheory.WilkiesConjectureWanted.WilkiesConjecture
open Set Filter Topology

noncomputable section

variable {n m d : ℕ}

private def partialGradient (p : Vec (n + m) → ℝ) (ε : ℝ) (z : Vec (n + m)) : Vec m :=
  fun j => ε * back n m z j + p z * fderiv ℝ p z (Pi.single (Fin.natAdd n j) 1)

private theorem partialGradient_cost {p : Vec (n + m) → ℝ} (hp : Cost Finset.univ d p) (ε : ℝ)
    (j : Fin m) : Cost Finset.univ (max 1 (d + d)) (fun z => partialGradient p ε z j) :=
  (((Cost.proj (Fin.natAdd n j)).const_mul ε).mono (le_max_left _ _)).add
    ((hp.mul (hp.direction _)).mono (le_max_right _ _))

private theorem partialGradient_eq {p : Vec (n + m) → ℝ} (hp : Cost Finset.univ d p)
    {x : Vec n} {ε : ℝ} {u a : Vec m}
    (h : IsLocalMin (fun y => ε * sumSq (y - a) + p (Fin.append x y) ^ 2) u) :
    partialGradient p ε (Fin.append x u) = ε • a := by
  obtain ⟨P, hP⟩ := (hp.slice x).exists_expPoly
  have he : p ∘ Fin.append x = fun y => expPolyEval P y := funext hP
  have hmin : IsLocalMin (fun y => ε * sumSq (y - a) + expPolyEval P y ^ 2) u := by
    simp only [← hP]; exact h
  funext i
  have hd := slice_deriv hp.diff x u i
  rw [he, expPoly_direction] at hd
  have h₀ := grad_eq_of_isLocalMin P ε a u hmin i
  rw [expPolyEval_mul, ← hP] at h₀
  simp only [partialGradient, back_append, ← hd]
  exact h₀

-- For a function of bounded degree and finitely many fibres, each with a component of the zero set
-- in a prescribed open set, one system has a regular solution over each fibre in its open set.
private theorem approx_block {ι : Type} {A : Set ι} (hf : A.Finite) (r : ι → Vec n)
    {p : Vec (n + m) → ℝ} (hp : Cost Finset.univ d p) {U : ι → Set (Vec m)}
    (ho : ∀ i ∈ A, IsOpen (U i))
    (hne : ∀ i ∈ A, ∃ z, p (Fin.append (r i) z) = 0 ∧
      connectedComponentIn {x | p (Fin.append (r i) x) = 0} z ⊆ U i) :
    ∃ F : Vec (n + m) → Vec m, (∀ j, Cost Finset.univ (max 1 (d + d)) (fun z => F z j)) ∧
      ∀ i ∈ A, ∃ z ∈ U i, F (Fin.append (r i) z) = 0 ∧
        detJac (squareSystem F) (Fin.append (r i) z) ≠ 0 := by
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i ∈ A, ∀ a : Vec m, sumSq a ≤ 1 →
      ∃ z ∈ U i, IsLocalMin (fun y => ε * sumSq (y - a) + p (Fin.append (r i) y) ^ 2) z := by
    apply hf.eventually_all.mpr
    intro i hi
    obtain ⟨z, hz, hsub⟩ := hne i hi
    exact component_minimum (hp.slice (r i)) (ho i hi) hz hsub
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε, hmin⟩ := (hpos.and hev).exists
  let Φ := fun i => partialGradient p ε ∘ Fin.append (r i)
  have hΦ : ∀ i, Differentiable ℝ (Φ i) := fun i => differentiable_pi.mpr fun j =>
    ((partialGradient_cost hp ε j).slice _).diff
  obtain ⟨a, ha, hreg⟩ := common_regular hf Φ hΦ hε
  let F := fun z => partialGradient p ε z - ε • a
  have hF : ∀ j, Cost Finset.univ (max 1 (d + d)) (fun z => F z j) :=
    fun j => (partialGradient_cost hp ε j).sub_const ((ε • a) j)
  refine ⟨F, hF, fun i hi => ?_⟩
  obtain ⟨z, hz, hm⟩ := hmin i hi a ha
  have he : Φ i z = ε • a := partialGradient_eq hp hm
  refine ⟨z, hz, sub_eq_zero.mpr he, square_regular hF _ _ ?_⟩
  have hder : fderiv ℝ (F ∘ Fin.append (r i)) z = fderiv ℝ (Φ i) z :=
    ((hΦ i z).hasFDerivAt.sub_const (ε • a)).fderiv
  rw [hder]
  exact hreg i hi z he

private def freeze (G : Vec m → ℝ) (π : Fin (n + 1) → Fin m) (z : Vec (n + m)) :=
  G (back n m z) ^ 2 + ∑ j : Fin n, (back n m z (π j.succ) - front n m z j) ^ 2

private theorem freeze_cost {G : Vec m → ℝ} (hG : Cost Finset.univ d G)
    (π : Fin (n + 1) → Fin m) : Cost Finset.univ (2 * max d 1) (freeze G π) := by
  unfold freeze
  refine Cost.add (((hG.reindex (Fin.natAdd n)).mono (le_max_left _ _)).pow 2) ?_
  exact Cost.sum _ (F := fun j z => (back n m z (π j.succ) - front n m z j) ^ 2) fun j _ =>
    (((Cost.proj (Fin.natAdd n (π j.succ))).sub (.proj (Fin.castAdd m j))).mono
      (le_max_right _ _)).pow 2

private theorem freeze_zero {G : Vec m → ℝ} {π : Fin (n + 1) → Fin m} {z : Vec m} {x : Vec n} :
    freeze G π (Fin.append x z) = 0 ↔ G z = 0 ∧ drop (z ∘ π) = x := by
  simp only [freeze, back_append, front_append]
  have hn : ∀ j : Fin n, 0 ≤ (z (π j.succ) - x j) ^ 2 := fun _ => sq_nonneg _
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun j _ => hn j)),
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)]
  simp [funext_iff, Fin.tail, sub_eq_zero]

variable {ι : Type} [Fintype ι] {P : ι → Vec m → ℝ} {S : Set (Vec m)}
  {π : Fin (n + 1) → Fin m} {A : Set (Vec (n + 1))}

-- A confined fibre component projects inside the prescribed neighborhood.
private theorem stratum_component_point (hp : ∀ i, Cost Finset.univ d (P i)) (hs : Saturated P S)
    (j : ℕ) {z : Vec (n + 1)} {U : Set (Vec (n + 1))} (hz : Confined ((fun x => x ∘ π) '' S) z U)
    (hj : z ∈ stratumImage P S π j) :
    let p := freeze (levelWitness P j) (projectDrop π)
    ∃ y, p (Fin.append (drop z) y) = 0 ∧ ∀ w ∈ connectedComponentIn
      {u | p (Fin.append (drop z) u) = 0} y, w ∘ projectDrop π ∈ U := by
  intro p
  obtain ⟨y, hy, he, hsub⟩ := component_stratum hp hs π j hj
  have hzy : p (Fin.append (drop z) y) = 0 := freeze_zero.mpr ⟨hy, congrArg drop he⟩
  let T := connectedComponentIn {u | p (Fin.append (drop z) u) = 0} y
  let pr := fun u : Vec (m + 1) => u ∘ projectDrop π
  have hyt : y ∈ T := mem_connectedComponentIn hzy
  have htc : IsPreconnected T := isPreconnected_connectedComponentIn
  have hT : ∀ u ∈ T, levelWitness P j u = 0 ∧ drop (pr u) = drop z := fun u hu =>
    freeze_zero.mp (connectedComponentIn_subset _ _ hu)
  have hpr : Continuous pr := continuous_pi fun i => continuous_apply (projectDrop π i)
  have hfib : ∀ w ∈ pr '' T, drop w = drop z := by
    rintro _ ⟨u, hu, rfl⟩; exact (hT u hu).2
  have hv := hz _ (hsub T hyt htc fun w hw => (hT w hw).1) (htc.image _ hpr.continuousOn)
    ⟨y, hyt, he⟩ hfib
  exact ⟨y, hzy, fun w hw => hv (mem_image_of_mem _ hw)⟩

-- For tests of bounded degree and a finite sample of one stratum that is confined to prescribed
-- open neighbourhoods, one system has regular solutions over all sample points that project into
-- them.
private theorem stratum_approx (hp : ∀ i, Cost Finset.univ d (P i)) (hs : Saturated P S)
    (j : ℕ) (hf : A.Finite) (hj : A ⊆ stratumImage P S π j) (U : Vec (n + 1) → Set (Vec (n + 1)))
    (ho : ∀ z ∈ A, IsOpen (U z))
    (ha : ∀ z ∈ A, Confined ((fun x => x ∘ π) '' S) z (U z)) :
    ∃ F : Vec (n + (m + 1)) → Vec (m + 1),
      (∀ l, Cost Finset.univ (regularDegree (Fintype.card ι) d) (fun z => F z l)) ∧
      ∀ z ∈ A, ∃ y, y ∘ projectDrop π ∈ U z ∧ F (Fin.append (drop z) y) = 0 ∧
        detJac (squareSystem F) (Fin.append (drop z) y) ≠ 0 := by
  let pr := fun u : Vec (m + 1) => u ∘ projectDrop π
  have hc : Continuous pr := continuous_pi fun i => continuous_apply (projectDrop π i)
  apply approx_block hf drop (freeze_cost (cost_levelWitness hp j).univ (projectDrop π))
    (U := fun z => pr ⁻¹' U z) (fun z hz => (ho z hz).preimage hc)
  intro z hz
  obtain ⟨y, hy, he⟩ := stratum_component_point hp hs j (ha z hz) (hj hz)
  exact ⟨y, hy, fun w hw => he w hw⟩

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open MathlibExt.ModelTheory.WilkiesConjectureWanted.WilkiesConjecture
open Set

noncomputable section

variable {α ι : Type} {n m d k r N g H C e : ℕ} {A : Set α} {L : ι → α → ℝ} {B δ : ℝ}

-- A cover of a sample by `N` sets admitting bounded approximate factorizations.
def FactorCover (A : Set α) (L : ι → α → ℝ) (N r : ℕ) (B δ : ℝ) : Prop :=
  ∃ T : Fin N → Set α, A ⊆ ⋃ j, T j ∧ ∀ j, Factors (T j) L r B δ

-- Half the reciprocal of the binary scale at precision `k`.
def tolerance (k : ℕ) := ((2 : ℝ) ^ k)⁻¹ / 2

-- Regular solutions of a system with `n` free parameters and `m` equations.
def smoothSet (F : Vec (n + m) → Vec m) :=
  {z | F z = 0 ∧ detJac (squareSystem F) z ≠ 0}

-- For at most `q` observables of degree at most `d` on finite samples of regular solutions of a
-- system of degree at most `e`, with parameters and observables strictly bounded in absolute value
-- by any given `B` with `0 < B ≤ 2 ^ k`, there is a factor cover by `N` sets of inner dimension
-- `(C * k) ^ n` and precision `tolerance k`.
def CompressionAt (n m e d q k N C : ℕ) :=
  ∀ (ι : Type) [Fintype ι], Fintype.card ι ≤ q →
    ∀ (F : Vec (n + m) → Vec m) (L : ι → Vec (n + m) → ℝ),
      (∀ j, Cost Finset.univ e (fun z => F z j)) → (∀ i, Cost Finset.univ d (L i)) →
      ∀ A ⊆ smoothSet F, A.Finite → ∀ B : ℝ, 0 < B → B ≤ 2 ^ k →
        (∀ z ∈ A, ∀ j, |front n m z j| < B) → (∀ z ∈ A, ∀ i, |L i z| < B) →
        FactorCover A L N ((C * k) ^ n) B (tolerance k)

-- For each fixed number `m` of equations and data of polynomial growth with positive `K`,
-- `CompressionAt` holds with a number of pieces of polynomial growth.
def RankBound (n C : ℕ) : Prop :=
  ∀ m (E D Q K : ℕ → ℕ → ℕ), Growth E → Growth D → Growth Q → Growth K →
    (∀ g H, 0 < K g H) → ∃ N : ℕ → ℕ → ℕ, Growth N ∧
      ∀ g H, CompressionAt n m (E g H) (D g H) (Q g H) (K g H) (N g H) C

private theorem input_lt (ht : 0 < k) (n C : ℕ) :
    k * ((n + 1) * degreeN n C k) < precisionN n C k := by
  have hd : 0 < degreeN n C k := by unfold degreeN; positivity
  rw [precisionN, accuracy, stepBits, ← mul_assoc k]
  apply Nat.mul_lt_mul_of_pos_right _ hd
  have ha : 0 < (n + 1) * k := by positivity
  rw [mul_comm k]
  exact lt_mul_of_one_lt_left ha (by omega)

private theorem precision_pos (ht : 0 < k) (n C : ℕ) : 0 < precisionN n C k :=
  (Nat.zero_le _).trans_lt (input_lt ht n C)

private theorem feature_lt (ht : 0 < k) {x : Vec (n + 1)} (hx : ∀ i, |x i| ≤ 2 ^ k)
    (j : Exps (n + 1) (degreeN n C k)) : |feature j x| < 2 ^ precisionN n C k := by
  rw [feature, Finset.abs_prod]
  calc ∏ i, |x i ^ (j i).val| ≤ ∏ _ : Fin (n + 1), (2 ^ k : ℝ) ^ degreeN n C k := by
        refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => ?_
        rw [abs_pow]
        exact (pow_le_pow_left₀ (abs_nonneg _) (hx i) _).trans
          (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (j i).isLt.le)
    _ = (2 : ℝ) ^ (k * ((n + 1) * degreeN n C k)) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul,
        mul_comm (n + 1), pow_mul]
    _ < _ := pow_lt_pow_right₀ (by norm_num) (input_lt ht n C)

private def vicinity (n C t : ℕ) (x : Vec (n + 1)) := {y : Vec (n + 1) |
  ∀ i : Exps (n + 1) (degreeN n C t), |feature i y| < 2 ^ precisionN n C t ∧
    |feature i x - feature i y| < tolerance (precisionN n C t)}

private theorem vicinity_open (n C t : ℕ) (x : Vec (n + 1)) : IsOpen (vicinity n C t x) := by
  rw [vicinity, ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  have h := (feature_cost i).diff.continuous
  exact (isOpen_lt h.abs continuous_const).inter
    (isOpen_lt (continuous_const.sub h).abs continuous_const)

private theorem vicinity_mem {x : Vec (n + 1)} {X : Set (Vec (n + 1))}
    (hx : x ∈ degreeHeightLE X g H)
    (C : ℕ) : x ∈ vicinity n C (bits g H) x := by
  intro i
  refine ⟨feature_lt (bits_pos _ _) (fun j => (abs_coord_le hx j).trans (bits_bound _ _)) i, ?_⟩
  rw [sub_self, abs_zero]; unfold tolerance; positivity

private theorem factor_projection {X A : Set (Vec (n + 1))} (ha : A ⊆ degreeHeightLE X g H)
    {β : Type} (w : Vec (n + 1) → β) (L : Exps (n + 1) (degreeN n C (bits g H)) → β → ℝ)
    (hcov : FactorCover (w '' A) L N (rankN n C (bits g H)) (2 ^ precisionN n C (bits g H))
      (tolerance (precisionN n C (bits g H))))
    (he : ∀ z ∈ A, ∀ i, |feature i z - L i (w z)| ≤ tolerance (precisionN n C (bits g H))) :
    Hypersurfaces A N ((n + 1) * degreeN n C (bits g H)) := by
  obtain ⟨T, ht, hT⟩ := hcov
  have hh := fun j => ((hT j).pullback w (C := A ∩ w ⁻¹' T j) (fun _ h => h.2)).approx
    (G := feature) (fun i z hz => he z hz.1 i)
  have hq := fun j => feature_hypersurface (C := C) (A := A ∩ w ⁻¹' T j)
    (inter_subset_left.trans ha) rfl (by simpa only [tolerance, add_halves] using hh j)
  choose q h₁ h₂ h₃ using hq
  refine ⟨q, fun j => ⟨h₁ j, h₂ j⟩, fun z hz => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp (ht (mem_image_of_mem w hz))
  exact ⟨j, h₃ j z ⟨hz, hj⟩⟩

private theorem from_stratum {X A : Set (Vec (n + 1))} [Fintype ι] {P : ι → Vec m → ℝ}
    {S : Set (Vec m)} {π : Fin (n + 1) → Fin m} (hP : ∀ i, Cost Finset.univ e (P i))
    (hs : Saturated P S)
    (hconf : ∀ z ∈ A, Confined ((fun z => z ∘ π) '' S) z (vicinity n C (bits g H) z))
    (hf : A.Finite) (ha : A ⊆ degreeHeightLE (transPart X) g H) {j : ℕ}
    (hj : A ⊆ stratumImage P S π j)
    (h : CompressionAt n (m + 1) (regularDegree (Fintype.card ι) e)
      ((n + 1) * degreeN n C (bits g H)) (degreeN n C (bits g H) ^ (n + 1))
      (precisionN n C (bits g H)) N C) : Hypersurfaces A N ((n + 1) * degreeN n C (bits g H)) := by
  let t := bits g H
  let K := precisionN n C t
  let D := degreeN n C t
  obtain ⟨F, hF, hsol⟩ := stratum_approx hP hs j hf hj
    (vicinity n C t) (fun _ _ => vicinity_open _ _ _ _) hconf
  choose! y hy hyF hdet using hsol
  let w := fun z => Fin.append (drop z) (y z)
  let τ := fun i => Fin.natAdd n (projectDrop π i)
  let L := fun (i : Exps (n + 1) D) (z : Vec (n + (m + 1))) => feature i (z ∘ τ)
  have hL : ∀ i, Cost Finset.univ ((n + 1) * D) (L i) := fun i => (feature_cost i).pullback τ
  have hw : ∀ z ∈ A, ∀ i, |L i (w z)| < 2 ^ K ∧ |feature i z - L i (w z)| < tolerance K := by
    intro z hz i
    have heq : w z ∘ τ = y z ∘ projectDrop π := by funext l; simp [w, τ]
    simp only [L, heq]; exact hy z hz i
  have hsub : w '' A ⊆ smoothSet F := by
    rintro _ ⟨z, hz, rfl⟩; exact ⟨hyF z hz, hdet z hz⟩
  have hfront : ∀ z ∈ w '' A, ∀ j, |front n (m + 1) z j| < 2 ^ K := by
    rintro _ ⟨z, hz, rfl⟩ i
    simp only [w, front_append]
    have ht : t < K := by
      have hp : 0 < (n + 1) * degreeN n C t := by unfold degreeN; positivity
      exact (Nat.le_mul_of_pos_right _ hp).trans_lt (input_lt (bits_pos g H) n C)
    exact ((abs_coord_le (ha hz) _).trans (bits_bound _ _)).trans_lt
      (pow_lt_pow_right₀ (by norm_num) ht)
  have hobs : ∀ z ∈ w '' A, ∀ i, |L i z| < 2 ^ K := by
    rintro _ ⟨z, hz, rfl⟩ i; exact (hw z hz i).1
  have hc := h _ (by simp [Exps, D, t]) F L hF hL (w '' A) hsub (hf.image _) _
    (by positivity) le_rfl hfront hobs
  exact factor_projection ha w L hc (fun z hz i => (hw z hz i).2.le)

-- A rank bound with `n` free parameters implies the hypersurface covers in dimension `n + 1`.
theorem RankBound.thin_cover (h : RankBound n C) : ThinCover (n + 1) := by
  intro m K E hk he
  have h₁ := (Growth.const 2).mul (((Growth.const 2).mul
    ((Growth.const 1).add ((Growth.const 2).mul (hk.mul he)))).max (.const 1))
  have hd : Growth (fun g H => regularDegree (K g H) (E g H)) :=
    (Growth.const 1).max (h₁.add h₁)
  have hg := growth_degreeN n C
  have hD := (Growth.const (n + 1)).mul hg
  obtain ⟨N, hN, hc⟩ := h (m + 1) _ _ _ _ hd hD (hg.pow (n + 1))
    (growth_precisionN n C) (fun g H => precision_pos (bits_pos g H) n C)
  refine ⟨_, _, (hk.add (.const 1)).mul hN, hD, fun g H X hX A ha hf => ?_⟩
  obtain ⟨Y, hY, hay, hconf⟩ := hX.confine (fun _ hz => (ha hz).1) hf
    (U := vicinity n C (bits g H)) (fun _ _ => vicinity_open _ _ _ _)
    (fun _ hz => vicinity_mem (ha hz) C)
  obtain ⟨ι, inst, P, S, π, hk', hP, hs, rfl⟩ := hY
  let U := fun j : Fin (K g H + 1) => A ∩ stratumImage P S π j.val
  have hu : ∀ z ∈ A, ∃ j, z ∈ U j := by
    intro z hz
    obtain ⟨u, hu, he⟩ := hay hz
    exact ⟨⟨_, Nat.lt_succ_of_le ((Finset.card_le_univ (active P u)).trans_eq hk')⟩,
      hz, u, ⟨hu, rfl⟩, he⟩
  have h₀ := hc g H
  rw [← hk'] at h₀
  simpa only [Fintype.card_fin] using hypersurfaces_union hu (fun j =>
    from_stratum (A := U j) (C := C) hP hs (fun _ hz => hconf _ hz.1)
      (hf.subset inter_subset_left) (inter_subset_left.trans ha) inter_subset_right h₀)

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open Set

noncomputable section

variable {α ι : Type} {n m k r s N M j : ℕ} {B δ : ℝ} {A : Set α} {L : ι → α → ℝ}

-- For `B ≥ 0`, increasing the inner dimension preserves the factorization bounds.
private theorem Factors.pad (h : Factors A L r B δ) (hb : 0 ≤ B)
    (hrs : r ≤ s) : Factors A L s B δ := by
  obtain ⟨a, φ, ha, hφ, he⟩ := h
  let u := fun (i : ι) (l : Fin s) => if h : l.val < r then a i ⟨l.val, h⟩ else 0
  let v := fun (l : Fin s) (z : α) => if h : l.val < r then φ ⟨l.val, h⟩ z else 0
  refine ⟨u, v, fun i l => ?_, fun l z hz => ?_, fun i z hz => ?_⟩
  · unfold u; split
    · apply ha
    · simpa
  · unfold v; split
    · exact hφ _ z hz
    · simp
  · have hsum : ∑ l, u i l * v l z = ∑ l, a i l * φ l z := by
      let ρ : Fin r → Fin s := Fin.castLE hrs
      have hρ : Function.Injective ρ := Fin.castLE_injective hrs
      symm
      apply Fintype.sum_of_injective ρ hρ
      · intro l hl
        have hn : ¬l.val < r := fun h => hl ⟨⟨l.val, h⟩, Fin.ext rfl⟩
        simp [u, hn]
      · intro l; simp [u, v, ρ]
    rw [hsum]; exact he i z hz

-- Let `k > 0`. If the functions are within `tolerance k / 2` of combinations of `4k` modes bounded
-- by one, and the coefficients have a factorization of inner dimension `r` and precision
-- `tolerance (4 * k)`, then the functions have one of inner dimension `4 * k * r` and precision
-- `tolerance k`.
private theorem factor_chain {a : ι × Fin (4 * k) → α → ℝ} {φ : Fin (4 * k) → α → ℝ}
    (hk : 0 < k) (hφ : ∀ l, ∀ x ∈ A, |φ l x| ≤ 1)
    (he : ∀ i, ∀ x ∈ A, |L i x - ∑ l, a (i, l) x * φ l x| ≤ tolerance k / 2)
    (h : Factors A a r B (tolerance (4 * k))) : Factors A L (4 * k * r) B (tolerance k) := by
  obtain ⟨u, v, hu, hv, h₀⟩ := h
  let E : Fin (4 * k) × Fin r ≃ Fin (4 * k * r) := finProdFinEquiv
  refine ⟨fun i l => u (i, (E.symm l).1) (E.symm l).2,
    fun l x => v (E.symm l).2 x * φ (E.symm l).1 x, fun i l => hu _ _, ?_, ?_⟩
  · intro l x hx
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hφ _ _ hx)).trans (hv _ _ hx)
  · intro i x hx
    have h₁ : (∑ l, u (i, (E.symm l).1) (E.symm l).2 * (v (E.symm l).2 x * φ (E.symm l).1 x)) =
        ∑ j, (∑ b, u (i, j) b * v b x) * φ j x := by
      rw [← Equiv.sum_comp E]
      simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Finset.sum_mul, mul_assoc]
    rw [h₁]
    refine (abs_sub_le _ (∑ l, a (i, l) x * φ l x) _).trans ?_
    have h₂ : |(∑ j, a (i, j) x * φ j x) - ∑ j, (∑ b, u (i, j) b * v b x) * φ j x| ≤
        (4 * k : ℕ) * tolerance (4 * k) := by
      rw [← Finset.sum_sub_distrib]
      have he' := bounded_sum (u := fun j => a (i, j) x * φ j x -
          (∑ b, u (i, j) b * v b x) * φ j x) (C := tolerance (4 * k)) (fun j => by
        rw [← sub_mul, abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hφ j x hx)).trans (h₀ _ x hx))
      simpa only [Fintype.card_fin] using he'
    apply (add_le_add (he i x hx) h₂).trans
    have h₃ : (4 * k : ℕ) * tolerance (4 * k) ≤ tolerance k / 2 := by
      have hk' : (8 : ℝ) * k ≤ 2 ^ (3 * k) := by
        have hlt : (k : ℝ) ≤ 2 ^ (k - 1) := by
          exact_mod_cast (show k ≤ 2 ^ (k - 1) by have := Nat.lt_two_pow_self (n := k - 1); omega)
        calc _ ≤ (2 : ℝ) ^ 3 * 2 ^ (k - 1) := by norm_num; linarith
          _ = 2 ^ (3 + (k - 1)) := by rw [pow_add]
          _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
      unfold tolerance
      rw [show 4 * k = 3 * k + k by omega, pow_add]
      push_cast
      field_simp
      linarith
    linarith

-- If `N` sets cover `A` and each has a factor cover by `M` sets, then `A` has one by `N * M` sets.
private theorem FactorCover.join {U : Fin N → Set α} (hc : A ⊆ ⋃ j, U j)
    (hu : ∀ j, FactorCover (U j) L M r B δ) : FactorCover A L (N * M) r B δ := by
  choose T ht hh using hu
  let E : Fin N × Fin M ≃ Fin (N * M) := finProdFinEquiv
  refine ⟨fun i => T (E.symm i).1 (E.symm i).2, fun x hx => ?_, fun _ => hh _ _⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hc hx)
  obtain ⟨l, hl⟩ := mem_iUnion.mp (ht j hj)
  exact mem_iUnion.mpr ⟨E (j, l), by simpa⟩

-- For `B ≥ 0` and `δ ≥ 0`, functions strictly bounded in absolute value by `B` on at most `N`
-- points have a cover by `N` pieces with factorizations of inner dimension one.
private theorem singleton_factor (hA : A.encard ≤ N) (hb : 0 ≤ B) (hd : 0 ≤ δ)
    (hL : ∀ x ∈ A, ∀ i, |L i x| < B) : FactorCover A L N 1 B δ := by
  classical
  let _ := (finite_of_encard_le_coe hA).fintype
  have hcard : Fintype.card A ≤ Fintype.card (Fin N) := by
    rw [Fintype.card_fin, ← Set.toFinset_card]
    rw [encard_eq_coe_toFinset_card] at hA
    exact_mod_cast hA
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let U := fun j => {x | ∃ hx : x ∈ A, e ⟨x, hx⟩ = j}
  refine ⟨U, fun x hx => mem_iUnion.mpr ⟨e ⟨x, hx⟩, hx, rfl⟩, fun j => ?_⟩
  rcases (U j).eq_empty_or_nonempty with h | ⟨x, hx, h⟩
  · rw [h]; exact ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => by simpa, by simp, by simp⟩
  refine ⟨fun i _ => L i x, fun _ _ => 1, fun i _ => (hL x hx i).le, by simp, ?_⟩
  rintro i y ⟨hy, h'⟩
  have he : y = x := congrArg Subtype.val (e.injective (h'.trans h.symm))
  simpa [he] using hd

-- The rank property in parameter dimension zero follows from the bound on simple zeros.
private theorem rank_zero : RankBound 0 1 := by
  intro m E D Q K he _ _ _ _
  refine ⟨_, ((Growth.const 1).max he).root (0 + m) (0 + m), ?_⟩
  intro g H ι _ _ F L hF _ A ha _ B hb _ _ hL
  rw [pow_zero]
  refine singleton_factor ?_ hb.le (by unfold tolerance; positivity) hL
  have hS := square_cost (fun j => (hF j).mono (le_max_right 1 _)) (le_max_left _ _)
  have hsub : A ⊆ SimpleZeros (squareSystem F) := by
    intro x hx
    obtain ⟨hz, hd⟩ := ha hx
    exact ⟨append_eq_zero.mpr ⟨Subsingleton.elim _ _, hz⟩, (detJac_eq _ _) ▸ hd⟩
  exact (encard_le_encard hsub).trans (simple_bound (s := Finset.univ) (r := 0 + m)
    (by simp) _ _ hS)

-- On the sample, the functions are within `tolerance k / 2` of combinations of `4k` modes bounded
-- by one, whose coefficients are functions of degree at most `d` evaluated at regular solutions of
-- one system of degree at most `e` with `n` free parameters; parameters and coefficients are
-- strictly bounded in absolute value by `B`.
def Expansion (A : Set α) (L : ι → α → ℝ) (n m e d k : ℕ) (B : ℝ) :=
  ∃ (F : Vec (n + m) → Vec m) (a : ι × Fin (4 * k) → Vec (n + m) → ℝ)
      (u : α → Vec (n + m)) (φ : Fin (4 * k) → α → ℝ),
    (∀ j, Cost Finset.univ e (fun z => F z j)) ∧ (∀ j, Cost Finset.univ d (a j)) ∧
    MapsTo u A (smoothSet F) ∧ (∀ z ∈ A, ∀ j, |front n m (u z) j| < B) ∧
    (∀ z ∈ A, ∀ j, |a j (u z)| < B) ∧ (∀ l, ∀ z ∈ A, |φ l z| ≤ 1) ∧
    ∀ i, ∀ z ∈ A, |L i z - ∑ l, a (i, l) (u z) * φ l z| ≤ tolerance k / 2

-- For `k > 0`, `C > 0`, `0 < B ≤ 2 ^ k` and a finite sample, approximations of the coefficients of
-- an expansion yield approximations of the original functions.
private theorem Expansion.cover [Fintype ι] {e d q C : ℕ} (hk : 0 < k) (hC : 0 < C)
    (hι : Fintype.card ι ≤ q) (hf : A.Finite) (hb : 0 < B) (hb' : B ≤ 2 ^ k)
    (h : Expansion A L n m e d k B)
    (hc : CompressionAt n m e d (q * (4 * k)) (4 * k) N C) :
    FactorCover A L N ((4 * C * k) ^ (n + 1)) B (tolerance k) := by
  obtain ⟨F, a, u, φ, hF, ha, hu, hu', ha', hφ, he⟩ := h
  have hs : u '' A ⊆ smoothSet F := image_subset_iff.mpr hu
  have hr : ∀ z ∈ u '' A, ∀ j, |front n m z j| < B := by
    rintro _ ⟨z, hz, rfl⟩; exact hu' z hz
  have ht : ∀ z ∈ u '' A, ∀ j, |a j z| < B := by
    rintro _ ⟨z, hz, rfl⟩; exact ha' z hz
  have hi : Fintype.card (ι × Fin (4 * k)) ≤ q * (4 * k) := by
    rw [Fintype.card_prod, Fintype.card_fin]; gcongr
  obtain ⟨T, hT, hfact⟩ := hc _ hi F a hF ha _ hs (hf.image _) B hb
    (hb'.trans (pow_le_pow_right₀ (by norm_num) (by omega))) hr ht
  refine ⟨fun i => A ∩ u ⁻¹' T i, fun z hz => ?_, fun i => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.mp (hT (mem_image_of_mem _ hz))
    exact mem_iUnion.mpr ⟨i, hz, hi⟩
  · have h₀ := (hfact i).pullback u (C := A ∩ u ⁻¹' T i) (fun _ h => h.2)
    refine (factor_chain (L := L) (A := A ∩ u ⁻¹' T i) (a := fun j z => a j (u z))
      (φ := φ) hk (fun l _ h => hφ l _ h.1) (fun j _ h => he j _ h.1) h₀).pad hb.le ?_
    rw [pow_succ, show C * (4 * k) = 4 * C * k by ring, mul_comm (4 * k)]
    exact Nat.mul_le_mul_left _ (by nlinarith)

-- For each fixed number `m` of equations and data of polynomial growth with positive `K`, the
-- finite samples of `CompressionAt` with `n + 1` free parameters split into a number of pieces of
-- polynomial growth with expansions over `n` free parameters, with a fixed number of equations and
-- degrees of polynomial growth.
def ExpansionBound (n : ℕ) : Prop :=
  ∀ m (E D Q K : ℕ → ℕ → ℕ), Growth E → Growth D → Growth Q → Growth K →
    (∀ g H, 0 < K g H) → ∃ (m' : ℕ) (N E' D' : ℕ → ℕ → ℕ),
      Growth N ∧ Growth E' ∧ Growth D' ∧ ∀ g H (ι : Type) [Fintype ι], Fintype.card ι ≤ Q g H →
        ∀ (F : Vec (n + 1 + m) → Vec m) (L : ι → Vec (n + 1 + m) → ℝ),
          (∀ j, Cost Finset.univ (E g H) (fun z => F z j)) →
          (∀ i, Cost Finset.univ (D g H) (L i)) →
          ∀ A ⊆ smoothSet F, A.Finite → ∀ B : ℝ, 0 < B → B ≤ 2 ^ K g H →
            (∀ z ∈ A, ∀ j, |front (n + 1) m z j| < B) → (∀ z ∈ A, ∀ i, |L i z| < B) →
            ∃ T : Fin (N g H) → Set (Vec (n + 1 + m)), A ⊆ ⋃ j, T j ∧
              ∀ j, T j ⊆ A ∧ Expansion (T j) L n m' (E' g H) (D' g H) (K g H) B

-- For `C > 0`, a rank bound with `n` free parameters and the expansion bound give the rank bound
-- with `n + 1` free parameters and constant `4 * C`.
private theorem RankBound.succ {C : ℕ} (hC : 0 < C) (h : RankBound n C) (he : ExpansionBound n) :
    RankBound (n + 1) (4 * C) := by
  intro m E D Q K hE hD hQ hK hk
  obtain ⟨m', N, E', D', hn, he', hd', hh⟩ := he m E D Q K hE hD hQ hK hk
  have hk' := (Growth.const 4).mul hK
  obtain ⟨M, hm, hc⟩ := h m' _ _ _ _ he' hd' (hQ.mul hk') hk'
    (fun g H => Nat.mul_pos (by decide) (hk g H))
  refine ⟨_, hn.mul hm, ?_⟩
  intro g H ι inst hι F L hF hL A ha hf B hb hb' hfront hv
  obtain ⟨T, ht, hex⟩ := hh g H ι hι F L hF hL A ha hf B hb hb' hfront hv
  exact FactorCover.join ht fun j => (hex j).2.cover (hk g H) hC hι (hf.subset (hex j).1)
    hb hb' (hc g H)

-- Expansion bounds in all dimensions give the rank bound in dimension `n` with constant `4 ^ n`.
theorem rank_induction (h : ∀ n, ExpansionBound n) (n : ℕ) : RankBound n (4 ^ n) := by
  induction n with
  | zero => exact rank_zero
  | succ n ih => rw [pow_succ']; exact ih.succ (by positivity) (h n)

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

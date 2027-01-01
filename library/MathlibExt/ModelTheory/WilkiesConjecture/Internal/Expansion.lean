/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.ModelTheory.WilkiesConjecture.Internal.Windows

/-!
# Regular systems for Taylor coefficients and the expansion bound
-/

@[expose] public section

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open Set

noncomputable section

variable {n m q e : ℕ} {F : Vec (n + 1) → Vec n} {w v : Vec (n + 2)}

-- The equations of a fibre obtained by subtracting a constant vector.
private def moved (F : Vec (n + 1) → Vec n) (b : Vec n) := fun z => F z - b

-- The degree bound on the augmented map survives subtraction of a constant vector.
private theorem moved_cost (hF : ∀ j, Cost Finset.univ e (fun z => augmented F z j)) (b : Vec n)
    (j : Fin (n + 1)) : Cost Finset.univ e (fun z => augmented (moved F b) z j) := by
  cases j using Fin.cases with
  | zero => exact hF 0
  | succ i =>
    simp only [augmented, moved, Fin.cons_succ, Pi.sub_apply]
    simpa only [augmented, Fin.cons_succ] using (hF i.succ).sub_const (b i)

private theorem jac_moved (F : Vec (n + 1) → Vec n) (b : Vec n) (z : Vec (n + 1)) :
    jac (augmented (moved F b)) z = jac (augmented F) z := by
  have h : augmented (moved F b) = fun z => augmented F z - prepend 0 b := by
    funext z i
    cases i using Fin.cases <;> simp [moved, augmented]
  rw [h, jac, jacobian, fderiv_sub_const]; rfl

-- Translating the target preserves the determinant of the augmented derivative.
private theorem det_moved (F : Vec (n + 1) → Vec n) (b : Vec n) :
    detJac (augmented (moved F b)) = detJac (augmented F) := by
  funext z; rw [detJac, jac_moved]; rfl

-- The lifted tangent field does not depend on the constant right hand side.
private theorem flow_moved (F : Vec (n + 1) → Vec n) (b : Vec n) :
    chartFlow (moved F b) = chartFlow F := by
  funext z; simp only [chartFlow, flow, det_moved, along, cramer, jac_moved]

-- The equations of the lifted curve, with the reciprocal-determinant equation first.
private def frame (F : Vec (n + 1) → Vec n) (w : Vec (n + 2)) :=
  prepend (w 0 * detJac (augmented F) (drop w) - 1) (F (drop w))

-- The degree bound for all components of the lifted frame.
private def frameDegree (n e : ℕ) := max (1 + (n + 1) * e) e

-- The lifted frame uses the original exponential coordinates and has degree at most
-- `frameDegree`.
private theorem frame_cost (hF : ∀ j, Cost Finset.univ e (fun z => augmented F z j))
    (i : Fin (n + 1)) : Cost Finset.univ (frameDegree n e) (fun w => frame F w i) := by
  cases i using Fin.cases with
  | zero =>
    exact (((Cost.proj 0).mul (detJac_cost hF).drop.univ).sub_const 1).mono (le_max_left _ _)
  | succ j =>
    simp only [frame, Fin.cons_succ]
    have hh : Cost Finset.univ e (fun z => F z j) := by
      simpa only [augmented, Fin.cons_succ] using hF j.succ
    exact hh.drop.univ.mono (le_max_right _ _)

-- The frame at a regular point recovers the original right hand side.
private theorem frame_value {b : Vec n} (hw : w ∈ chartSet
    (moved F b)) : frame F w = prepend 0 b := by
  obtain ⟨he, hd⟩ := slack_eq_zero.mp hw
  rw [det_moved] at hd
  rw [moved, sub_eq_zero] at he
  simp [frame, he, hd]

-- The derivative of deleting the initial coordinate is the same map.
private theorem fderiv_drop (x v : Vec (n + 1)) : fderiv ℝ drop x v = drop v := by
  have hd : Differentiable ℝ (drop (n := n)) :=
    differentiable_pi.mpr fun i => differentiable_apply _
  funext i
  rw [← fderiv_coord hd]
  change fderiv ℝ (fun z : Vec (n + 1) => z i.succ) x v = _
  rw [(hasFDerivAt_apply i.succ x (𝕜 := ℝ)).fderiv]; rfl

private theorem derivative_frame (hF : ∀ j, Cost Finset.univ e (fun z => augmented F z j))
    (w v : Vec (n + 2)) :
    fderiv ℝ (frame F) w v = prepend
      (w 0 * fderiv ℝ (detJac (augmented F)) (drop w) (drop v) +
        detJac (augmented F) (drop w) * v 0) (fderiv ℝ F (drop w) (drop v)) := by
  have hdrop : Differentiable ℝ (drop (n := n + 1)) :=
    differentiable_pi.mpr fun i => differentiable_apply _
  have hd : Differentiable ℝ F := by
    refine differentiable_pi.mpr fun i => ?_
    simpa only [augmented, Fin.cons_succ] using (hF i.succ).diff
  have h₀ := (((hasFDerivAt_apply 0 w (𝕜 := ℝ)).fun_mul
    (((detJac_cost hF).diff _).hasFDerivAt.comp w (hdrop w).hasFDerivAt)).sub_const 1)
  have h₁ := (hd _).hasFDerivAt.comp w (hdrop w).hasFDerivAt
  have H := h₀.finCons (F' := fun _ : Fin (n + 1) => ℝ) h₁
  have he := congrArg (fun L : Vec (n + 2) →L[ℝ] Vec (n + 1) => L v) H.fderiv
  refine he.trans ?_
  change prepend (w 0 * fderiv ℝ (detJac (augmented F)) (drop w) (fderiv ℝ drop w v) +
    detJac (augmented F) (drop w) * v 0) (fderiv ℝ F (drop w) (fderiv ℝ drop w v)) = _
  rw [fderiv_drop]

-- For a system of bounded degree, the derivative of the augmented system records the free
-- coordinate followed by `dF`.
private theorem augmented_deriv (hF : ∀ j, Cost Finset.univ e (fun z => augmented F z j))
    (x v : Vec (n + 1)) : fderiv ℝ (augmented F) x v = prepend (v 0) (fderiv ℝ F x v) := by
  have hd : Differentiable ℝ F := by
    refine differentiable_pi.mpr fun i => ?_
    simpa only [augmented, Fin.cons_succ] using (hF i.succ).diff
  unfold augmented
  rw [fderiv_prepend (hasFDerivAt_apply 0 _ (𝕜 := ℝ)).differentiableAt (hd _),
    (hasFDerivAt_apply 0 _ (𝕜 := ℝ)).fderiv]
  rfl

private theorem kernel_frame (hF : ∀ j, Cost Finset.univ e (fun z => augmented F z j))
    {b : Vec n} (hw : w ∈ chartSet (moved F b)) (hv : fderiv ℝ (frame F) w v = 0) :
    v = abscissa v • chartFlow F w := by
  let D := detJac (augmented F)
  let A := cramer (augmented F) (axis n 1)
  have hD : w 0 * D (drop w) = 1 := by
    have hh := (slack_eq_zero.mp hw).2
    rwa [det_moved] at hh
  have hn := right_ne_zero_of_mul_eq_one hD
  have h₀ : w 0 = (D (drop w))⁻¹ := mul_right_cancel₀ hn (hD.trans (inv_mul_cancel₀ hn).symm)
  rw [derivative_frame hF] at hv
  have h₁ : fderiv ℝ F (drop w) (drop v) = 0 := by
    funext i; simpa only [Fin.cons_succ, Pi.zero_apply] using congrFun hv i.succ
  have h₂ : drop v = abscissa v • (w 0 • A (drop w)) := by
    have hdet : (fderiv ℝ (augmented F) (drop w)).det ≠ 0 := by rw [← detJac_eq]; exact hn
    have hi := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr
      ((det_ne_iff _).mp hdet) : (fderiv ℝ (augmented F) (drop w)).toLinearMap.ker = ⊥)
    rw [h₀]
    apply hi
    change fderiv ℝ (augmented F) _ _ = fderiv ℝ (augmented F) _
      (abscissa v • velocity (augmented F) (axis n 1) (drop w))
    rw [map_smul, jac_velocity _ _ hn, augmented_deriv hF, h₁]
    funext i
    cases i using Fin.cases <;> simp [axis, abscissa]
  have hh : w 0 * fderiv ℝ D (drop w) (drop v) + D (drop w) * v 0 = 0 := congrFun hv 0
  rw [h₂, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hh
  have he : v 0 = abscissa v * (-(w 0 ^ 3 * along A D (drop w))) := by
    unfold along partialD
    rw [h₀] at hh ⊢
    field_simp at hh ⊢
    linarith
  funext i
  cases i using Fin.cases with
  | zero => exact he
  | succ j =>
    simp only [chartFlow, flow, Pi.smul_apply, Fin.cons_succ]
    exact congrFun h₂ j

-- For a system of bounded degree, a differentiable scalar condition that is transverse at a point
-- of the chart completes the frame to a square system with invertible derivative there.
private theorem hit_regular (hF : ∀ j, Cost Finset.univ e (fun z => augmented F z j))
    {b : Vec n} (hw : w ∈ chartSet (moved F b)) {P : Vec (n + 2) → ℝ} (hp : Differentiable ℝ P)
    (ht : along (chartFlow F) P w ≠ 0) :
    detJac (fun x => prepend (P x) (frame F x)) w ≠ 0 := by
  have hd : Differentiable ℝ (frame F) := differentiable_pi.mpr fun j => (frame_cost hF j).diff
  rw [detJac_eq, det_ne_iff]
  intro v hv
  rw [fderiv_prepend (hp w) (hd w)] at hv
  have he : fderiv ℝ (frame F) w v = 0 := by
    funext i; simpa only [Fin.cons_succ, Pi.zero_apply] using congrFun hv i.succ
  have h₀ : fderiv ℝ P w v = 0 := congrFun hv 0
  have h₁ := kernel_frame hF hw he
  rw [h₁, map_smul, smul_eq_mul] at h₀
  exact h₁.trans (by rw [(mul_eq_zero.mp h₀).resolve_right ht, zero_smul])

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

noncomputable section

variable {n m r s d : ℕ}

-- Pair two square systems, subtracting a function of the first block in the second.
private def stack (F : Vec n → Vec n) (G : Vec m → Vec m) (p : Vec n → Vec m) (z : Vec (n + m)) :=
  Fin.append (F (front n m z)) (G (back n m z) - p (front n m z))

private theorem line_append (x v : Vec (n + m)) (t : ℝ) :
    front n m (line x v t) = line (front n m x) (front n m v) t ∧
    back n m (line x v t) = line (back n m x) (back n m v) t := ⟨rfl, rfl⟩

private theorem stack_diff {F : Vec n → Vec n} {G : Vec m → Vec m} {p : Vec n → Vec m}
    (hf : Differentiable ℝ F) (hg : Differentiable ℝ G) (hp : Differentiable ℝ p) :
    Differentiable ℝ (stack F G p) := by
  have hl : Differentiable ℝ (front n m) := differentiable_pi.mpr fun _ => differentiable_apply _
  have hr : Differentiable ℝ (back n m) := differentiable_pi.mpr fun _ => differentiable_apply _
  apply differentiable_pi.mpr
  intro i
  cases i using Fin.addCases with
  | left i =>
    simp only [stack, Fin.append_left]
    exact differentiable_pi.mp (hf.comp hl) i
  | right i =>
    simp only [stack, Fin.append_right]
    exact differentiable_pi.mp ((hg.comp hr).sub (hp.comp hl)) i

private theorem stack_deriv {F : Vec n → Vec n} {G : Vec m → Vec m} {p : Vec n → Vec m}
    (hf : Differentiable ℝ F) (hg : Differentiable ℝ G) (hp : Differentiable ℝ p)
    (x v : Vec (n + m)) :
    fderiv ℝ (stack F G p) x v = Fin.append (fderiv ℝ F (front n m x) (front n m v))
      (fderiv ℝ G (back n m x) (back n m v) - fderiv ℝ p (front n m x) (front n m v)) := by
  have h₀ := ((stack_diff hf hg hp) _).hasFDerivAt.comp_hasDerivAt 0 (line_deriv x v 0)
  rw [line_zero] at h₀
  have h₁ := (hf _).hasFDerivAt.comp_hasDerivAt 0 (line_deriv (front n m x) (front n m v) 0)
  have h₂ := (hg _).hasFDerivAt.comp_hasDerivAt 0 (line_deriv (back n m x) (back n m v) 0)
  have h₃ := (hp _).hasFDerivAt.comp_hasDerivAt 0 (line_deriv (front n m x) (front n m v) 0)
  rw [line_zero] at h₁ h₂ h₃
  apply h₀.unique
  apply hasDerivAt_pi.mpr
  intro i
  cases i using Fin.addCases with
  | left j =>
    simp only [Function.comp_apply, stack, Fin.append_left]
    exact hasDerivAt_pi.mp h₁ j
  | right j =>
    simp only [Function.comp_apply, stack, Fin.append_right]
    exact hasDerivAt_pi.mp (h₂.sub h₃) j

-- For differentiable maps, a block triangular system has an invertible derivative where both
-- diagonal blocks have one.
private theorem stack_regular {F : Vec n → Vec n} {G : Vec m → Vec m} {p : Vec n → Vec m}
    (hf : Differentiable ℝ F) (hg : Differentiable ℝ G) (hp : Differentiable ℝ p)
    {x : Vec n} {y : Vec m} (hx : detJac F x ≠ 0) (hy : detJac G y ≠ 0) :
    detJac (stack F G p) (Fin.append x y) ≠ 0 := by
  rw [detJac_eq, det_ne_iff] at hx hy ⊢
  intro v hv
  rw [stack_deriv hf hg hp, front_append, back_append, append_eq_zero] at hv
  have h₁ := hx _ hv.1
  have h₂ := hv.2
  rw [h₁, map_zero, sub_zero] at h₂
  exact (append_blocks v (n := n) (m := m)).symm.trans (append_eq_zero.mpr ⟨h₁, hy _ h₂⟩)

-- The map `z ↦ (p z, frame F z)`, cut out by one scalar test in addition to the frame.
private def hit (F : Vec (n + 1) → Vec n) (p : Vec (n + 2) → ℝ) (z : Vec (n + 2)) :=
  prepend (p z) (frame F z)

-- For a system of bounded degree, the parameter has derivative one along the lifted field at every
-- chart point.
private theorem abscissa_along {F : Vec (n + 1) → Vec n} {b : Vec n} {w : Vec (n + 2)}
    (hw : w ∈ chartSet (moved F b)) (hf : ∀ j, Cost Finset.univ d (fun z => augmented F z j)) :
    along (chartFlow F) abscissa w = 1 := by
  have h := (slack_eq_zero.mp hw).2
  rw [det_moved] at h
  have hn := right_ne_zero_of_mul_eq_one h
  have hv := jac_velocity (axis n 1) _ hn
  rw [augmented_deriv hf] at hv
  have he : velocity (augmented F) (axis n 1) (drop w) 0 = 1 := congrFun hv 0
  have hw' : w 0 = (detJac (augmented F) (drop w))⁻¹ :=
    mul_right_cancel₀ hn (h.trans (inv_mul_cancel₀ hn).symm)
  change fderiv ℝ (fun z : Vec (n + 2) => z (Fin.succ (0 : Fin (n + 1)))) w _ = 1
  rw [(hasFDerivAt_apply _ w (𝕜 := ℝ)).fderiv]
  change chartFlow F w (Fin.succ (0 : Fin (n + 1))) = _
  simp only [chartFlow, flow, Fin.cons_succ, hw']
  exact he

-- Translating a square system by a constant preserves the Jacobian determinant.
private theorem detJac_sub_const (G : Vec n → Vec n) (v : Vec n) (x : Vec n) :
    detJac (fun z => G z - v) x = detJac G x := by
  rw [detJac_eq, fderiv_sub_const, detJac_eq]

-- Concatenate a left and right endpoint tuple and then the center tuple.
private def triple (l r u : Vec n) := Fin.append (Fin.append l r) u

-- The correction to the scalar equation of the center from the two endpoints.
private def centerChange (n : ℕ) (t : ℝ) (z : Vec ((n + 2) + (n + 2))) :=
  prepend (mix t (abscissa (front (n + 2) (n + 2) z)) (abscissa (back (n + 2) (n + 2) z)))
    (0 : Vec (n + 1))

-- The three equations for the two endpoints and the center at a fixed base parameter.
private def threeSystems (F : Vec (n + 1) → Vec n) (P Q : Vec (n + 2) → ℝ) (b : Vec n) (δ t : ℝ) :=
  let target := prepend δ (prepend 0 b)
  stack (stack (fun z => hit F P z - target) (fun z => hit F Q z - target) (fun _ => 0))
    (fun z => hit F abscissa z - prepend 0 (prepend 0 b)) (centerChange n t)

-- The three selected points solve the block system.
private theorem three_zero {F : Vec (n + 1) → Vec n} {P Q : Vec (n + 2) → ℝ} {b : Vec n}
    {δ t : ℝ} {l r u : Vec (n + 2)} (hl : l ∈ chartSet (moved F b))
    (hr : r ∈ chartSet (moved F b)) (hu : u ∈ chartSet (moved F b))
    (hP : P l = δ) (hQ : Q r = δ) (ht : abscissa u = mix t (abscissa l) (abscissa r)) :
    threeSystems F P Q b δ t (triple l r u) = 0 := by
  simp only [threeSystems, triple, stack, front_append, back_append, append_eq_zero, sub_zero,
    sub_eq_zero, hit, frame_value hl, frame_value hr, frame_value hu, hP, hQ, centerChange, ht]
  refine ⟨⟨trivial, trivial⟩, ?_⟩
  funext i; cases i using Fin.cases <;> simp

private theorem hit_diff {F : Vec (n + 1) → Vec n} {P : Vec (n + 2) → ℝ}
    (hf : ∀ j, Cost Finset.univ d (fun z => augmented F z j)) (hp : Differentiable ℝ P) :
    Differentiable ℝ (hit F P) := by
  apply differentiable_pi.mpr
  intro i; cases i using Fin.cases with
  | zero => exact hp
  | succ i => simp only [hit, Fin.cons_succ]; exact (frame_cost hf i).diff

-- For a system of bounded degree and differentiable tests, the system of both endpoints and the
-- center has an invertible derivative at transverse hits.
private theorem three_regular {F : Vec (n + 1) → Vec n} {P Q : Vec (n + 2) → ℝ} {b : Vec n}
    {l r u : Vec (n + 2)} (hf : ∀ j, Cost Finset.univ d (fun z => augmented F z j))
    (hp : Differentiable ℝ P) (hq : Differentiable ℝ Q)
    (hl : l ∈ chartSet (moved F b)) (hr : r ∈ chartSet (moved F b)) (hu : u ∈ chartSet (moved F b))
    (hP : along (chartFlow F) P l ≠ 0) (hQ : along (chartFlow F) Q r ≠ 0) (δ t : ℝ) :
    detJac (threeSystems F P Q b δ t) (triple l r u) ≠ 0 := by
  have hφ : Differentiable ℝ (abscissa (n := n)) := differentiable_apply _
  have h₀ : Differentiable ℝ (centerChange n t) := by
    apply differentiable_pi.mpr
    intro i; cases i using Fin.cases with
    | zero => simp only [centerChange, Fin.cons_zero, AffineMap.lineMap_apply_ring', front, back,
        abscissa, Fin.tail, Fin.appendEquiv_symm_apply]; fun_prop
    | succ i => simp only [centerChange, Fin.cons_succ]; exact differentiable_const _
  refine stack_regular (stack_diff ((hit_diff hf hp).sub_const _) ((hit_diff hf hq).sub_const _)
    (differentiable_const _)) ((hit_diff hf hφ).sub_const _) h₀ ?_ ?_
  · apply stack_regular ((hit_diff hf hp).sub_const _) ((hit_diff hf hq).sub_const _)
      (differentiable_const _)
    · rw [detJac_sub_const]; exact hit_regular hf hl hp hP
    · rw [detJac_sub_const]; exact hit_regular hf hr hq hQ
  · rw [detJac_sub_const]
    exact hit_regular hf hu hφ (by rw [abscissa_along hu hf]; exact one_ne_zero)

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

noncomputable section

variable {n m k e d l : ℕ}

-- All components of a vector function have degree at most `d`.
private def VectorCost (d : ℕ) (F : Vec n → Vec m) := ∀ i, Cost Finset.univ d (fun z => F z i)

private theorem VectorCost.reindex {F : Vec n → Vec m} (h : VectorCost d F) (π : Fin n → Fin l) :
    VectorCost d (fun z => F (z ∘ π)) := fun i => (h i).reindex π

private theorem VectorCost.sub {F G : Vec n → Vec m} (h : VectorCost d F) (h' : VectorCost d G) :
    VectorCost d (fun z => F z - G z) := fun i => (h i).sub (h' i)

private theorem VectorCost.append {F : Vec n → Vec m} {G : Vec n → Vec l}
    (h : VectorCost d F) (h' : VectorCost d G) :
    VectorCost d (fun z => Fin.append (F z) (G z)) := by
  intro j
  cases j using Fin.addCases with
  | left i => simp only [Fin.append_left]; exact h i
  | right i => simp only [Fin.append_right]; exact h' i

private theorem VectorCost.cons {f : Vec n → ℝ} {F : Vec n → Vec m}
    (h : VectorCost d F) (h' : Cost Finset.univ d f) :
    VectorCost d (fun z => prepend (f z) (F z)) := by
  intro i; cases i using Fin.cases with
  | zero => exact h'
  | succ i => simp only [Fin.cons_succ]; exact h i

private theorem cost_hit {F : Vec (n + 1) → Vec n} {P : Vec (n + 2) → ℝ}
    (hf : VectorCost e (augmented F)) (hp : Cost Finset.univ d P) (hle : frameDegree n e ≤ d) :
    VectorCost d (hit F P) :=
  VectorCost.cons (F := frame F) (fun i => (frame_cost hf i).mono hle) hp

-- The block size for the two endpoints and their center.
private abbrev tripleSize (n : ℕ) := (n + 2) + (n + 2) + (n + 2)

-- The triple equations with the right hand side evaluated at a free parameter.
private def lower (F : Vec (n + 1) → Vec n) (P Q : Vec (n + 2) → ℝ) (b : Vec m → Vec n) (δ t : ℝ)
    (z : Vec (m + tripleSize n)) :=
  threeSystems F P Q (b (front m (tripleSize n) z)) δ t (back m (tripleSize n) z)

private theorem cost_center (t : ℝ) (hd : 1 ≤ d) : VectorCost d (centerChange n t) := by
  refine VectorCost.cons (F := fun _ => 0) (fun _ => .constant _) ?_
  let i := Fin.castAdd (n + 2) (Fin.succ (0 : Fin (n + 1)))
  let j := Fin.natAdd (n + 2) (Fin.succ (0 : Fin (n + 1)))
  simp only [AffineMap.lineMap_apply_ring]
  exact (((Cost.proj i).const_mul (1 - t)).add ((Cost.proj j).const_mul t)).mono hd

-- The lower system has a common degree bound from its endpoints, frame and parameter map.
private theorem lower_cost {F : Vec (n + 1) → Vec n} {P Q : Vec (n + 2) → ℝ} {b : Vec m → Vec n}
    (hf : VectorCost e (augmented F)) (hp : Cost Finset.univ d P) (hq : Cost Finset.univ d Q)
    (hb : VectorCost d b) (hle : frameDegree n e ≤ d) (hd : 1 ≤ d) (δ t : ℝ) :
    VectorCost d (lower F P Q b δ t) := by
  let N := n + 2
  let i := Fin.natAdd m (m := tripleSize n)
  let j := (@Fin.castAdd (N + N) N)
  let l := i ∘ j ∘ Fin.castAdd N (n := N)
  let r := i ∘ j ∘ Fin.natAdd N (m := N)
  let u := i ∘ Fin.natAdd (N + N) (m := N)
  have hB : VectorCost d (fun z => b (front m (tripleSize n) z)) := hb.reindex _
  have ht := fun c : ℝ => (hB.cons (Cost.constant 0)).cons (Cost.constant c)
  have h₁ := ((cost_hit hf hp hle).reindex l).sub (ht δ)
  have h₂ := ((cost_hit hf hq hle).reindex r).sub (ht δ)
  have h₃ := ((cost_hit hf (P := abscissa) ((Cost.proj _).mono hd) hle).reindex u).sub (ht 0)
  have h₄ := (cost_center (n := n) t hd).reindex (i ∘ j)
  have hzero : VectorCost d (fun _ : Vec (m + tripleSize n) => (0 : Vec N)) := fun _ => .constant _
  exact (h₁.append (h₂.sub hzero)).append (h₃.sub h₄)

-- Under the stated degree bounds, two transverse endpoint hits and the prescribed center on the
-- same lifted fibre give a regular solution of the lower system, with the parameters of that fibre.
private theorem lower_regular {F : Vec (n + 1) → Vec n} {P Q : Vec (n + 2) → ℝ} {b : Vec m → Vec n}
    {x : Vec m} {l r u : Vec (n + 2)} {δ t : ℝ} (hf : VectorCost e (augmented F))
    (hp : Cost Finset.univ d P) (hq : Cost Finset.univ d Q) (hb : VectorCost d b)
    (hle : frameDegree n e ≤ d) (hd : 1 ≤ d)
    (hl : l ∈ chartSet (moved F (b x))) (hr : r ∈ chartSet (moved F (b x)))
    (hu : u ∈ chartSet (moved F (b x))) (hpl : P l = δ) (hqr : Q r = δ)
    (hcu : abscissa u = mix t (abscissa l) (abscissa r))
    (hP : along (chartFlow F) P l ≠ 0) (hQ : along (chartFlow F) Q r ≠ 0) :
    Fin.append x (triple l r u) ∈ smoothSet (lower F P Q b δ t) := by
  have he : lower F P Q b δ t ∘ Fin.append x = threeSystems F P Q (b x) δ t := by
    funext z; simp only [Function.comp_apply, lower, front_append, back_append]
  constructor
  · exact (congrFun he _).trans (three_zero hl hr hu hpl hqr hcu)
  · refine square_regular (lower_cost hf hp hq hb hle hd δ t) x _ ?_
    rw [he, ← detJac_eq]
    exact three_regular hf hp.diff hq.diff hl hr hu hP hQ _ _

-- One normalized coefficient as a function of all the lower system's coordinates.
private def coeffRead (m : ℕ) (V : Vec (n + 2) → Vec (n + 2)) (p : Vec (n + 2) → ℝ) (c : ℝ)
    (j : ScaleBin k) (h : Fin (4 * k)) (z : Vec (m + tripleSize n)) :=
  let t := back m (tripleSize n) z
  let b := front ((n + 2) + (n + 2)) (n + 2) t
  modeCoeff V p c j (front (n + 2) (n + 2) b) (back (n + 2) (n + 2) b)
    (back ((n + 2) + (n + 2)) (n + 2) t) h

-- Reading a coefficient on a concatenated triple gives the designated mode coefficient.
private theorem coeffRead_apply (x : Vec m) (V : Vec (n + 2) → Vec (n + 2)) (p : Vec (n + 2) → ℝ)
    (c : ℝ) (j : ScaleBin k) (h : Fin (4 * k)) (l r u : Vec (n + 2)) :
    coeffRead m V p c j h (Fin.append x (triple l r u)) = modeCoeff V p c j l r u h := by
  simp only [coeffRead, back_append, triple, front_append]

-- Degree bound for the normalized coefficients of orders below `4k`.
private def readCost (d e k : ℕ) := max 1 ((4 * k) * e + d) + 4 * k

-- If `p` has cost at most `d` and every component of `V` has cost at most `e`, the normalized
-- coefficients of orders below `4k` have cost at most `readCost d e k`.
private theorem coeffRead_cost {V : Vec (n + 2) → Vec (n + 2)} {p : Vec (n + 2) → ℝ}
    (hp : Cost Finset.univ d p) (hv : VectorCost e V) (m : ℕ) (c : ℝ)
    (j : ScaleBin k) (h : Fin (4 * k)) :
    Cost Finset.univ (readCost d e k) (coeffRead m V p c j h) := by
  let N := n + 2
  let i := Fin.natAdd m (m := tripleSize n)
  let f := (@Fin.castAdd (N + N) N)
  let l := i ∘ f ∘ Fin.castAdd N (n := N)
  let r := i ∘ f ∘ Fin.natAdd N (m := N)
  let u := i ∘ Fin.natAdd (N + N) (m := N)
  let z₀ : Fin N := Fin.succ 0
  have hr := ((Cost.proj (s := Finset.univ) (r z₀)).sub (.proj (l z₀))).const_mul (widthWeight k j)
  have hc := ((tilt_cost hp hv c h.val).reindex u).const_mul (h.val.factorial : ℝ)⁻¹
  rw [show coeffRead m V p c j h = fun z => (h.val.factorial : ℝ)⁻¹ *
      tilt V p c h.val (z ∘ u) * (widthWeight k j * (z (r z₀) - z (l z₀))) ^ h.val by
    funext z; unfold coeffRead modeCoeff normalized; dsimp only; rw [div_eq_inv_mul]; rfl]
  refine (hc.mul (hr.pow _)).mono ?_
  unfold readCost
  exact Nat.add_le_add (max_le_max le_rfl
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ h.isLt.le) _)) (by simp)

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open Set

noncomputable section

variable {α ι κ : Type} {A : Set α} {K : ι → α → ℝ}
  {n m e d k q N M : ℕ} {B : ℝ}

-- A finite splitting into sets supporting a lower-dimensional expansion.
private def Splitting (A : Set α) (L : ι → α → ℝ) (n m e d k N : ℕ) (B : ℝ) :=
  ∃ T : Fin N → Set α, A ⊆ ⋃ j, T j ∧ ∀ j, T j ⊆ A ∧ Expansion (T j) L n m e d k B

private theorem empty_expansion : Expansion (∅ : Set α) K n m e d k B := by
  exact ⟨fun _ => 0, fun _ _ => 0, fun _ => 0, fun _ _ => 0, fun _ => .constant _,
    fun _ => .constant _, mapsTo_empty _ _, by simp, by simp, by simp, by simp⟩

-- A cover by at most `N` subsets with expansions gives a splitting into `N` sets.
private theorem splitting_of_cover [Fintype κ] (hcard : Fintype.card κ ≤ N) (U : κ → Set α)
    (hc : ∀ z ∈ A, ∃ i, z ∈ U i)
    (h : ∀ i, U i ⊆ A ∧ Expansion (U i) K n m e d k B) : Splitting A K n m e d k N B := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (β := Fin N) (by simpa using hcard)
  let T := fun j => if hj : ∃ i, f i = j then U hj.choose else ∅
  refine ⟨T, fun z hz => ?_, fun j => ?_⟩
  · obtain ⟨i, hi⟩ := hc z hz
    have h' : ∃ i', f i' = f i := ⟨i, rfl⟩
    exact mem_iUnion.mpr ⟨f i, by
      simp only [T, dite_eq_left h', f.injective h'.choose_spec]; exact hi⟩
  · unfold T
    split
    · exact h _
    · exact ⟨empty_subset _, empty_expansion⟩

-- If at most `N` subsets cover `A` and each splits into `M` sets with expansions, `A` splits into
-- `N * M` sets.
private theorem splitting_join [Fintype κ] (hcard : Fintype.card κ ≤ N) (U : κ → Set α)
    (hc : ∀ z ∈ A, ∃ i, z ∈ U i)
    (h : ∀ i, U i ⊆ A ∧ Splitting (U i) K n m e d k M B) : Splitting A K n m e d k (N * M) B := by
  choose T ht he using fun i => (h i).2
  refine splitting_of_cover (κ := κ × Fin M) (by rw [Fintype.card_prod, Fintype.card_fin]; gcongr)
    (fun j => T j.1 j.2) ?_ (fun j => ⟨(he _ _).1.trans (h _).1, (he _ _).2⟩)
  intro z hz
  obtain ⟨i, hi⟩ := hc z hz
  obtain ⟨j, hj⟩ := mem_iUnion.mp (ht i hi)
  exact ⟨(i, j), hj⟩

-- Number of labels formed by the two endpoint tests and the normalized window.
private def leafCount (q k : ℕ) :=
  (2 + q * (2 + 4 * k)) * ((2 + q * (2 + 4 * k)) * subCount (4 * k + 1))

-- Joint degree bound on the parameter map, guard functions and frame.
private def leafDegree (n e d k : ℕ) :=
  max 1 (max (frameDegree n e) (guardCost d (flowDegree (n + 1) e) k))

-- Number of pieces for a single parameter choice grows polynomially.
private theorem Growth.leafCount {Q K : ℕ → ℕ → ℕ} (hQ : Growth Q) (hK : Growth K) :
    Growth (fun g H => Internal.leafCount (Q g H) (K g H)) := by
  have h := (Growth.const 2).add (hQ.mul ((Growth.const 2).add ((Growth.const 4).mul hK)))
  have h₁ := ((Growth.const 4).mul hK).add (.const 1)
  have h₂ : Growth (fun g H => subCount (4 * K g H + 1)) := by
    simp only [subCount_eq, binCount]
    exact (Growth.const 2).mul (((((Growth.const 1).add (h₁.mul (.const 16))).mul
      ((Growth.const 1).add ((Growth.const 4).mul h₁))).add (.const 1)).add (.const 1))
  exact h.mul (h.mul h₂)

variable {F : Vec (n + 1) → Vec n} {L : ι → Vec (n + 2) → ℝ} {b : Vec m → Vec n}
  {w : α → Vec (n + 2)} {x : α → Vec m} {c R δ : ℝ}

private theorem on_label (hF : VectorCost e (augmented F))
    (hL : ∀ i, Cost Finset.univ d (L i)) (hb : VectorCost 1 b)
    (hfront : ∀ z ∈ A, ∀ i, |x z i| < B)
    {a a' : Gate ι k} {j : ScaleBin k}
    (h : ∀ z ∈ A, ∃ l r u, WindowData (moved F (b (x z))) (chartFlow F) L k B c R δ
      (w z) a a' j l r u) :
    Expansion A (fun i z => L i (w z)) m (tripleSize n) (leafDegree n e d k)
      (readCost d (flowDegree (n + 1) e) k) k B := by
  classical
  choose! l r u hw using h
  let V := chartFlow F
  have hv : VectorCost (flowDegree (n + 1) e) V := flow_cost hF (axis n 1)
  let G := guards V L k B c R
  have hg : ∀ i, Cost Finset.univ (leafDegree n e d k) (G i) := fun i =>
    (guards_cost hL hv k B c R i).mono ((le_max_right _ _).trans (le_max_right _ _))
  have hb' : VectorCost (leafDegree n e d k) b := fun i => (hb i).mono (le_max_left _ _)
  have he : frameDegree n e ≤ leafDegree n e d k := (le_max_left _ _).trans (le_max_right _ _)
  have hd : 1 ≤ leafDegree n e d k := le_max_left _ _
  let f := lower F (G a) (G a') b δ (centerWeight k j)
  let Y := fun z => Fin.append (x z) (triple (l z) (r z) (u z))
  let coeff := fun i : ι × Fin (4 * k) => coeffRead m V (L i.1) c j i.2
  have hφ : ∀ z ∈ A, ∃ φ : Fin (4 * k) → ℝ, (∀ i, |φ i| ≤ 1) ∧
      ∀ i, |L i (w z) - ∑ h, coeff (i, h) (Y z) * φ h| ≤ tolerance k / 2 := by
    intro z hz
    obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := hw z hz
    simp only [coeff, Y, coeffRead_apply]; exact h
  choose! φ hφ₁ hφ₂ using hφ
  refine ⟨f, coeff, Y, (fun i z => φ z i), lower_cost hF (hg a) (hg a') hb' he hd _ _,
    fun i => coeffRead_cost (hL i.1) hv _ _ _ _, ?_, ?_, ?_, fun i z hz => hφ₁ z hz i,
    fun i z hz => hφ₂ z hz i⟩
  · intro z hz
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, _⟩ := hw z hz
    exact lower_regular hF (hg a) (hg a') hb' he hd h₁ h₂ h₃ h₄ h₅ h₈ h₆ h₇
  · intro z hz i; simp only [Y, front_append]; exact hfront z hz i
  · intro z hz i
    obtain ⟨_, _, _, _, _, _, _, _, hc, _⟩ := hw z hz
    simp only [coeff, Y, coeffRead_apply]; exact hc _ _

-- Let `k > 0` and `0 < B ≤ 2 ^ k`. Take a finite sample on the lifted fibres of a system of bounded
-- degree, whose right hand side is a map of degree at most one of the remaining parameters, with
-- these parameters and the abscissae strictly bounded in absolute value by `B`. If at most `q`
-- observables of bounded degree are strictly bounded by `B` in absolute value and have absolute
-- slopes at most one, the sample splits into `leafCount q k` sets with expansions over the
-- remaining parameters.
private theorem leaf_split [Fintype ι] (hq : Fintype.card ι ≤ q) (hk : 0 < k)
    (hB : 0 < B) (hB' : B ≤ 2 ^ k) (hf : A.Finite)
    (hF : VectorCost e (augmented F)) (hL : ∀ i, Cost Finset.univ d (L i)) (hb : VectorCost 1 b)
    (hfront : ∀ z ∈ A, ∀ i, |x z i| < B)
    (hw : ∀ z ∈ A, w z ∈ chartSet (moved F (b (x z))))
    (hu : ∀ z ∈ A, |abscissa (w z)| < B) (hbound : ∀ z ∈ A, ∀ i, |L i (w z)| < B)
    (hslope : ∀ z ∈ A, ∀ i, |along (chartFlow F) (L i) (w z)| ≤ 1) :
    Splitting A (fun i z => L i (w z)) m (tripleSize n) (leafDegree n e d k)
      (readCost d (flowDegree (n + 1) e) k) k (leafCount q k) B := by
  classical
  obtain ⟨c, R, δ, hwin⟩ := choose_windows hk hB hB' hf (fun z => moved F (b (x z))) w
    (fun _ _ => moved_cost hF _) (fun _ _ => (flow_moved _ _).symm)
    (flow_cost hF (axis n 1)) hL hw hu hbound hslope
  let Idx := Gate ι k × Gate ι k × ScaleBin k
  let U := fun r : Idx => {z ∈ A | ∃ l s u, WindowData (moved F (b (x z))) (chartFlow F) L
    k B c R δ (w z) r.1 r.2.1 r.2.2 l s u}
  have hcard : Fintype.card Idx ≤ leafCount q k := by
    change Fintype.card (Gate ι k × Gate ι k × ScaleBin k) ≤ _
    rw [Fintype.card_prod, Fintype.card_prod]
    have h : Fintype.card (Gate ι k) ≤ 2 + q * (2 + 4 * k) := by
      simp only [Gate, Fintype.card_sum, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin]
      gcongr
    unfold leafCount
    exact Nat.mul_le_mul h (Nat.mul_le_mul h le_rfl)
  refine splitting_of_cover hcard U ?_ (fun i => ⟨fun _ h => h.1, ?_⟩)
  · intro z hz
    obtain ⟨a, a', j, h⟩ := hwin z hz
    exact ⟨(a, a', j), hz, h⟩
  · exact on_label (x := x) (w := w) (a := i.1) (a' := i.2.1) (j := i.2.2)
      (c := c) (R := R) (δ := δ) hF hL hb (fun z h => hfront z h.1) (fun _ h => h.2)

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

noncomputable section

variable {n e d : ℕ} {G : Vec n → Vec n} {p : Vec n → ℝ} {z : Vec n} {i : Fin n}

-- Replace the `i`-th equation by `p(z) = s`, where `s` is the new parameter.
private def changeAxis (G : Vec n → Vec n) (i : Fin n) (p : Vec n → ℝ) (w : Vec (n + 1)) :=
  Function.update (G (drop w)) i (p (drop w) - w 0)

-- Degree bound for the map after a parameter change.
private def axisDegree (e d : ℕ) := max 1 (max e d)

-- The new augmented system has degree bounded by the larger input degree or one.
private theorem axis_cost (hG : VectorCost e G) (i : Fin n) (hp : Cost Finset.univ d p) :
    VectorCost (axisDegree e d) (augmented (changeAxis G i p)) := by
  have h₀ : 1 ≤ axisDegree e d := le_max_left _ _
  have h₁ : e ≤ axisDegree e d := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : d ≤ axisDegree e d := (le_max_right _ _).trans (le_max_right _ _)
  intro j
  cases j using Fin.cases with
  | zero => exact (Cost.proj 0).mono h₀
  | succ j =>
    simp only [augmented, Fin.cons_succ, changeAxis]
    by_cases h : j = i
    · simp only [h, Function.update_self]
      exact (hp.drop.univ.mono h₂).sub ((Cost.proj 0).mono h₀)
    · simp only [Function.update_of_ne h]
      exact (hG j).drop.univ.mono h₁

private theorem axis_derivative (hG : VectorCost e G) (i : Fin n) (hp : Cost Finset.univ d p)
    (w v : Vec (n + 1)) :
    fderiv ℝ (augmented (changeAxis G i p)) w v =
      prepend (v 0) (Function.update (fderiv ℝ G (drop w) (drop v)) i
        (fderiv ℝ p (drop w) (drop v) - v 0)) := by
  have h := axis_cost hG i hp
  have hg : Differentiable ℝ G := differentiable_pi.mpr fun j => (hG j).diff
  have hf : Differentiable ℝ (changeAxis G i p) := by
    apply differentiable_pi.mpr
    intro j
    simpa only [augmented, Fin.cons_succ] using (h j.succ).diff
  have hd : Differentiable ℝ (drop (n := n)) :=
    differentiable_pi.mpr fun j => differentiable_apply _
  rw [augmented_deriv h]
  congr 1
  funext j
  rw [← fderiv_coord hf]
  by_cases he : j = i
  · subst j
    simp only [changeAxis, Function.update_self]
    have h' := ((hp.diff _).hasFDerivAt.comp w (hd w).hasFDerivAt).fun_sub
      (hasFDerivAt_apply 0 w (𝕜 := ℝ))
    change fderiv ℝ (fun x => (p ∘ drop) x - x 0) w v = _
    rw [h'.fderiv]
    change fderiv ℝ p _ (fderiv ℝ drop w v) - v 0 = _
    rw [fderiv_drop]
  · simp only [changeAxis, Function.update_of_ne he]
    change fderiv ℝ (fun x => (G ∘ drop) x j) w v = _
    rw [fderiv_coord (hg.comp hd)]
    rw [((hg _).hasFDerivAt.comp w (hd w).hasFDerivAt).fderiv]
    change fderiv ℝ G _ (fderiv ℝ drop w v) j = _
    rw [fderiv_drop]

-- At a regular point, a vector on which all components of the derivative but the `i`-th vanish is a
-- multiple of the `i`-th velocity.
private theorem velocity_multiple (hz : detJac G z ≠ 0) (i : Fin n) (v : Vec n)
    (h : ∀ j, j ≠ i → fderiv ℝ G z v j = 0) :
    v = fderiv ℝ G z v i • velocity G (Pi.single i 1) z := by
  have hdet : (fderiv ℝ G z).det ≠ 0 := by rw [← detJac_eq]; exact hz
  have hinj : Function.Injective (fderiv ℝ G z) :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ((det_ne_iff _).mp hdet))
  apply hinj
  rw [map_smul, jac_velocity _ _ hz]
  funext j
  by_cases he : j = i
  · simp [he]
  · simp [he, h j he]

-- The slope of an observable in the coordinate direction of the original parameters.
private def slope (G : Vec n → Vec n) (i : Fin n) (p : Vec n → ℝ) (z : Vec n) :=
  fderiv ℝ p z (velocity G (Pi.single i 1) z)

-- For maps of bounded degree, reparametrization by a function of nonzero slope keeps the derivative
-- invertible.
private theorem axis_regular (hG : VectorCost e G) (hp : Cost Finset.univ d p) (hz : detJac G z ≠ 0)
    (hα : slope G i p z ≠ 0) :
    detJac (augmented (changeAxis G i p)) (prepend (p z) z) ≠ 0 := by
  rw [detJac_eq, det_ne_iff]
  intro v hv
  rw [axis_derivative hG i hp] at hv; simp only [Fin.tail_cons] at hv
  have h₀ : v 0 = 0 := congrFun hv 0
  have h₁ : fderiv ℝ p z (drop v) = 0 := by
    have h' := congrFun hv i.succ
    simpa only [Fin.cons_succ, Function.update_self, h₀, sub_zero, Pi.zero_apply] using h'
  have h₂ : ∀ j, j ≠ i → fderiv ℝ G z (drop v) j = 0 := by
    intro j h
    simpa only [Fin.cons_succ, Function.update_of_ne h, Pi.zero_apply] using congrFun hv j.succ
  have h₃ := velocity_multiple hz i (drop v) h₂
  rw [h₃, map_smul, smul_eq_mul] at h₁
  have h₄ : drop v = 0 := h₃.trans (by rw [(mul_eq_zero.mp h₁).resolve_right hα, zero_smul])
  funext j
  cases j using Fin.cases with
  | zero => exact h₀
  | succ j => exact congrFun h₄ j

-- For maps of bounded degree, the velocity with the new parameter is the old velocity divided by
-- the slope of the chosen function, if that slope is nonzero.
private theorem axis_velocity (hG : VectorCost e G) (hp : Cost Finset.univ d p)
    (hz : detJac G z ≠ 0)
    (hα : slope G i p z ≠ 0) :
    velocity (augmented (changeAxis G i p)) (axis n 1) (prepend (p z) z) =
      prepend 1 ((slope G i p z)⁻¹ • velocity G (Pi.single i 1) z) := by
  have h := axis_regular hG hp hz hα
  let f := augmented (changeAxis G i p)
  let y := prepend (p z) z
  have hdet : (fderiv ℝ f y).det ≠ 0 := by rw [← detJac_eq]; exact h
  have hinj : Function.Injective (fderiv ℝ f y) :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ((det_ne_iff _).mp hdet))
  apply hinj
  unfold f y
  rw [jac_velocity _ _ h, axis_derivative hG i hp]
  simp only [Fin.tail_cons, Fin.cons_zero, map_smul]
  rw [jac_velocity _ _ hz]
  have hs : fderiv ℝ p z (velocity G (Pi.single i 1) z) = slope G i p z := rfl
  rw [hs, smul_eq_mul, inv_mul_cancel₀ hα, sub_self]
  unfold axis
  congr 1
  funext j
  by_cases he : j = i
  · simp [he]
  · simp [he]

-- In the lifted chart of the new parameter, every differentiable function has the quotient of the
-- two original slopes as its slope, if the chosen function has nonzero slope.
private theorem axis_slope (hG : VectorCost e G) (hp : Cost Finset.univ d p) (hz : detJac G z ≠ 0)
    (hα : slope G i p z ≠ 0) {Q : Vec n → ℝ} (hQ : Differentiable ℝ Q) :
    let F := changeAxis G i p
    let w := extended (augmented F) (prepend (p z) z)
    along (chartFlow F) (fun w => Q (drop (drop w))) w = (slope G i p z)⁻¹ * slope G i Q z := by
  intro F w
  have hd : ∀ m : ℕ, Differentiable ℝ (drop (n := m)) := fun _ =>
    differentiable_pi.mpr fun _ => differentiable_apply _
  have hflow : drop (chartFlow F w) = velocity (augmented F) (axis n 1) (prepend (p z) z) := by
    simp only [chartFlow, flow, w, extended, Fin.tail_cons, Fin.cons_zero, velocity]
  have he := ((hQ _).hasFDerivAt.comp (drop w) (hd n _).hasFDerivAt).comp w
    (hd (n + 1) w).hasFDerivAt
  change fderiv ℝ ((Q ∘ drop) ∘ drop) w (chartFlow F w) = _
  rw [he.fderiv]
  change fderiv ℝ Q (drop (drop w)) (fderiv ℝ drop (drop w)
    (fderiv ℝ drop w (chartFlow F w))) = _
  rw [fderiv_drop, fderiv_drop, hflow]
  unfold F w
  simp only [extended, Fin.tail_cons, axis_velocity hG hp hz hα, map_smul, smul_eq_mul, slope]

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open Set

noncomputable section

variable {ι : Type} {n m d e k q : ℕ} {B : ℝ}

private def unitIndex (n m : ℕ) : Fin (n + 1 + m) := Fin.castAdd m 0

private def offset (m : ℕ) (x : Vec n) := Fin.append (prepend 0 x) (0 : Vec m)

private theorem offset_cost : VectorCost 1 (offset (n := n) m) := by
  intro i
  cases i using Fin.addCases with
  | left i =>
    simp only [offset, Fin.append_left]
    cases i using Fin.cases with
    | zero => exact .constant 0
    | succ i => simp only [Fin.cons_succ]; exact .proj _
  | right i => simp only [offset, Fin.append_right]; exact .constant _

private def alternatives (m n : ℕ) (L : ι → Vec (n + 1 + m) → ℝ) : Option ι → Vec (n + 1 + m) → ℝ
  | none => fun z => z (unitIndex n m)
  | some i => L i

private def freeTail (n m : ℕ) (z : Vec (n + 1 + m)) := drop (front (n + 1) m z)

variable {F : Vec (n + 1 + m) → Vec m} {L : ι → Vec (n + 1 + m) → ℝ} {z : Vec (n + 1 + m)}
  {A : Set (Vec (n + 1 + m))}

private theorem main_axis (hz : z ∈ smoothSet F)
    (hF : ∀ j, Cost Finset.univ e (fun z => F z j)) :
    slope (squareSystem F) (unitIndex n m) (alternatives m n L none) z = 1 := by
  let i := unitIndex n m
  let G := squareSystem F
  have hG : Differentiable ℝ G := differentiable_pi.mpr fun j =>
    (square_cost (fun l => (hF l).mono (le_max_right 1 e)) (le_max_left _ _) j).diff
  have he : alternatives m n L none = fun z => G z i := by
    funext x; simp [alternatives, G, squareSystem, i, unitIndex, front]
  unfold slope
  rw [he, fderiv_coord hG, jac_velocity _ _ hz.2]
  simp [i]

private theorem offset_eq (hz : z ∈ smoothSet F) (p : Vec (n + 1 + m) → ℝ) :
    changeAxis (squareSystem F) (unitIndex n m) p (prepend (p z) z) = offset m
        (freeTail n m z) := by
  funext i
  simp only [changeAxis, Fin.tail_cons, Fin.cons_zero, sub_self, unitIndex, squareSystem, offset]
  cases i using Fin.addCases with
  | left j =>
    cases j using Fin.cases with
    | zero => simp
    | succ j =>
      have hn : Fin.castAdd m j.succ ≠ Fin.castAdd m (0 : Fin (n + 1)) :=
        (Fin.castAdd_injective _ _).ne (Fin.succ_ne_zero j)
      simp [hn, freeTail, Fin.tail]
  | right j =>
    have hn : Fin.natAdd (n + 1) j ≠ Fin.castAdd m (0 : Fin (n + 1)) := by
      intro h; have := congrArg Fin.val h; simp at this
    simp [hn, hz.1]

-- The slope of the alternative `j` is maximal in absolute value among those of the free coordinate
-- and the observables.
private def dominates (F : Vec (n + 1 + m) → Vec m) (L : ι → Vec (n + 1 + m) → ℝ)
    (j : Option ι) (z : Vec (n + 1 + m)) :=
  ∀ j', |slope (squareSystem F) (unitIndex n m) (alternatives m n L j') z| ≤
    |slope (squareSystem F) (unitIndex n m) (alternatives m n L j) z|

private def chartDegree (e d : ℕ) := axisDegree (max 1 e) (max 1 d)

private theorem steepest_split [Fintype ι] (hq : Fintype.card ι ≤ q) (hk : 0 < k)
    (hF : ∀ j, Cost Finset.univ e (fun z => F z j)) (hL : ∀ j, Cost Finset.univ d (L j))
    (ha : A ⊆ smoothSet F) (hf : A.Finite) (hB : 0 < B) (hB' : B ≤ 2 ^ k)
    (hfront : ∀ z ∈ A, ∀ j, |front (n + 1) m z j| < B) (hbound : ∀ z ∈ A, ∀ j, |L j z| < B)
    (j : Option ι) (hdom : ∀ z ∈ A, dominates F L j z) :
    Splitting A L n (tripleSize (n + 1 + m)) (leafDegree (n + 1 + m) (chartDegree e d) d k)
      (readCost d (flowDegree ((n + 1 + m) + 1) (chartDegree e d)) k) k (leafCount q k) B := by
  let i := unitIndex n m
  let p := alternatives m n L j
  let G := squareSystem F
  let R := changeAxis G i p
  let w := fun z => extended (augmented R) (prepend (p z) z)
  let W := fun h y => L h (drop (drop y))
  have hp : Cost Finset.univ (max 1 d) p := by
    unfold p; cases j with
    | none => exact (Cost.proj _).mono (le_max_left _ _)
    | some l => exact (hL l).mono (le_max_right _ _)
  have hG : VectorCost (max 1 e) G := square_cost (fun l => (hF l).mono
    (le_max_right _ _)) (le_max_left _ _)
  have hR : VectorCost (chartDegree e d) (augmented R) := axis_cost hG i hp
  have hw : ∀ z ∈ A, slope G i p z ≠ 0 := by
    intro z hz
    have he := hdom z hz none
    rw [main_axis (ha hz) hF, abs_one] at he
    exact abs_pos.mp (zero_lt_one.trans_le he)
  have hreg : ∀ z ∈ A, w z ∈ chartSet (moved R (offset m (freeTail n m z))) := by
    intro z hz
    apply slack_eq_zero.mpr
    simp only [w, extended, Fin.tail_cons, Fin.cons_zero, det_moved, moved]
    exact ⟨sub_eq_zero.mpr (offset_eq (ha hz) p),
      inv_mul_cancel₀ (axis_regular hG hp (ha hz).2 (hw z hz))⟩
  have haxis : ∀ z ∈ A, |abscissa (w z)| < B := by
    intro z hz
    simp only [abscissa, w, extended, Fin.tail_cons, Fin.cons_zero]
    unfold p; cases j with
    | none => exact hfront _ hz 0
    | some j => exact hbound _ hz j
  have hobs : ∀ z ∈ A, ∀ l, |W l (w z)| < B := by
    intro z hz l; simp only [W, w, extended, Fin.tail_cons]; exact hbound _ hz _
  have hs : ∀ z ∈ A, ∀ l, |along (chartFlow R) (W l) (w z)| ≤ 1 := by
    intro z hz l
    have he := axis_slope hG hp (ha hz).2 (hw z hz) (hL l).diff
    change along (chartFlow R) (W l) (w z) = _ at he
    rw [he, abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr (hw z hz)), mul_one]
    exact hdom z hz (some l)
  have he := leaf_split (x := freeTail n m) (w := w) (L := W) hq hk hB hB' hf hR
    (fun l => (hL l).drop.drop.univ) offset_cost
    (fun _ hz l => hfront _ hz l.succ) hreg haxis hobs hs
  have heq : (fun l z => W l (w z)) = L := by funext l z; simp [W, w, extended]
  rwa [heq] at he

-- For a fixed number of equations and input bounds of polynomial growth with strictly positive
-- precision parameter `K`, removing one free parameter gives the expansion bound with a number of
-- pieces of polynomial growth.
private theorem expansion_bound (n : ℕ) : ExpansionBound n := by
  intro m E D Q K he hd hq hk hpos
  let N := n + 1 + m
  have hA : Growth (fun g H => chartDegree (E g H) (D g H)) :=
    (Growth.const 1).max (((Growth.const 1).max he).max ((Growth.const 1).max hd))
  have hm := (Growth.const (N + 1)).mul hA
  have hv : Growth (fun g H => flowDegree (N + 1) (chartDegree (E g H) (D g H))) :=
    (Growth.const 3).add (hm.add hm)
  have h₄ := (Growth.const 4).mul hk
  have h₂ := ((Growth.const 1).add hm).max hA
  have h₃ := (Growth.const 2).mul ((Growth.const 1).max (((h₄.add (.const 2)).mul hv).add hd))
  have hE : Growth (fun g H => leafDegree N (chartDegree (E g H) (D g H)) (D g H) (K g H)) :=
    (Growth.const 1).max (h₂.max h₃)
  have hD : Growth (fun g H => readCost (D g H) (flowDegree (N + 1) (chartDegree (E g H)
      (D g H))) (K g H)) := ((Growth.const 1).max ((h₄.mul hv).add hd)).add h₄
  refine ⟨tripleSize N, _, _, _, (hq.add (.const 1)).mul (hq.leafCount hk), hE, hD, ?_⟩
  intro g H ι inst hι F L hF hL A ha hf B hb hb' hfront hobs
  let U := fun j => {z ∈ A | dominates F L j z}
  have hc : ∀ z ∈ A, ∃ j, z ∈ U j := by
    intro z hz
    obtain ⟨j, -, hmax⟩ := Finset.exists_max_image Finset.univ
      (fun j => |slope (squareSystem F) (unitIndex n m) (alternatives m n L j) z|)
      Finset.univ_nonempty
    exact ⟨j, hz, fun i => hmax i (Finset.mem_univ i)⟩
  exact splitting_join (by rw [Fintype.card_option]; omega) U hc fun j =>
    ⟨fun _ h => h.1, steepest_split hι (hpos g H) hF hL (fun _ h => ha h.1)
      (hf.subset (fun _ h => h.1)) hb hb' (fun _ h => hfront _ h.1) (fun _ h => hobs _ h.1)
      j (fun _ h => h.2)⟩

-- For fixed ambient and presentation dimensions and bounds of polynomial growth on the number and
-- degree of tests, the transcendental parts of all sets of the corresponding sample format have at
-- most `B g H` points of degree at most `g` and height at most `H`, for one `B` of polynomial
-- growth.
theorem uniform_all (n : ℕ) : UniformCount n :=
  count_of_covers (fun m => (rank_induction expansion_bound m).thin_cover) n

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

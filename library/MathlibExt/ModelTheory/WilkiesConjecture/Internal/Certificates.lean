/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.ModelTheory.WilkiesConjecture.Internal.Traces

/-!
# Existential tests and simple critical point counts
-/

@[expose] public section

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open Set MvPolynomial

noncomputable section

variable {ι κ μ : Type} {P Q : (ι → ℝ) → Prop} {f g : (ι → ℝ) → ℝ}

-- A predicate represented by projection of one exponential equation.
def Cert (P : (ι → ℝ) → Prop) := IsExpExistential {a | P a}

-- A predicate for which both truth values have existential certificates.
def Decision (P : (ι → ℝ) → Prop) := Cert P ∧ Cert (fun a => ¬ P a)

-- A function given by an exponential polynomial in its variables.
def Expr (f : (ι → ℝ) → ℝ) := ∃ p : MvPolynomial (ι ⊕ ι) ℝ, ∀ a, f a = expPolyEval p a

-- Equivalent predicates have the same certificates.
theorem Cert.congr (h : Cert P) (he : ∀ a, P a ↔ Q a) : Cert Q :=
  funext (fun a => propext (he a)) ▸ h

-- A fixed proposition has a constant test.
theorem Cert.const (p : Prop) : Cert (fun _ : ι → ℝ => p) := by
  by_cases h : p
  · simpa [Cert, h] using (isExpExistential_univ (ι := ι))
  · simpa [Cert, h] using (isExpExistential_empty (ι := ι))

-- A conjunction combines the certificates.
theorem Cert.and (h : Cert P) (k : Cert Q) : Cert fun a => P a ∧ Q a :=
  IsExpExistential.inter h k

-- A disjunction selects a certificate.
theorem Cert.or (h : Cert P) (k : Cert Q) : Cert fun a => P a ∨ Q a :=
  IsExpExistential.union h k

-- Finite conjunctions of tests are tests.
theorem Cert.all [Finite κ] {P : (ι → ℝ) → κ → Prop} (h : ∀ j, Cert fun a => P a j) :
    Cert fun a => ∀ j, P a j := by
  have ht := isExpExistential_iInter (X := fun j => {a | P a j}) h
  exact Cert.congr (P := fun a => a ∈ ⋂ j, {a | P a j}) ht (by simp)

-- Finite disjunctions of tests are tests.
theorem Cert.any [Finite κ] {P : (ι → ℝ) → κ → Prop} (h : ∀ j, Cert fun a => P a j) :
    Cert fun a => ∃ j, P a j := by
  classical
  let _ := Fintype.ofFinite κ
  suffices ∀ s : Finset κ, Cert fun a => ∃ j ∈ s, P a j by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (Cert.const (ι := ι) False)
  | @insert j s _ ih => exact ((h j).or ih).congr (by simp)

-- A further finite tuple of real witnesses can be existentially quantified.
theorem Cert.witness [Finite κ] {P : (ι → ℝ) → (κ → ℝ) → Prop}
    (h : Cert fun a : ι ⊕ κ → ℝ => P (a ∘ Sum.inl) (a ∘ Sum.inr)) :
    Cert fun a => ∃ w, P a w := by
  have he := IsExpExistential.exists (μ := κ) h
  simpa [Cert] using he

-- Coordinate substitution preserves a test.
private theorem Cert.rename (h : Cert P) (σ : ι → κ) : Cert fun a : κ → ℝ => P (a ∘ σ) :=
  IsExpExistential.preimage h σ

-- A real constant is an expression.
theorem Expr.const (c : ℝ) : Expr fun _ : ι → ℝ => c := ⟨C c, by simp⟩

-- Reading a coordinate is an expression.
theorem Expr.coord (i : ι) : Expr fun a : ι → ℝ => a i := ⟨X (.inl i), by simp⟩

-- Exponentiating a coordinate is an expression.
theorem Expr.exp (i : ι) : Expr fun a : ι → ℝ => Real.exp (a i) := ⟨X (.inr i), by simp⟩

-- Coordinate substitutions preserve expressions.
theorem Expr.rename (h : Expr f) (σ : ι → κ) : Expr fun a : κ → ℝ => f (a ∘ σ) := by
  obtain ⟨p, hp⟩ := h; exact ⟨renameExp σ p, by simp [hp, expPolyEval_renameExp]⟩

-- Adding expressions gives an expression.
theorem Expr.add (h : Expr f) (k : Expr g) : Expr fun a => f a + g a := by
  obtain ⟨p, hp⟩ := h; obtain ⟨q, hq⟩ := k; exact ⟨p + q, by simp [hp, hq]⟩

-- Multiplying expressions gives an expression.
theorem Expr.mul (h : Expr f) (k : Expr g) : Expr fun a => f a * g a := by
  obtain ⟨p, hp⟩ := h; obtain ⟨q, hq⟩ := k; exact ⟨p * q, by simp [hp, hq]⟩

-- Subtracting expressions gives an expression.
theorem Expr.sub (h : Expr f) (k : Expr g) : Expr fun a => f a - g a := by
  obtain ⟨p, hp⟩ := h; obtain ⟨q, hq⟩ := k; exact ⟨p - q, by simp [hp, hq]⟩

-- Natural powers preserve expressions.
theorem Expr.pow (h : Expr f) (d : ℕ) : Expr fun a => f a ^ d := by
  obtain ⟨p, hp⟩ := h; exact ⟨p ^ d, by simp [hp]⟩

-- A finite sum of expressions is an expression.
theorem Expr.sum (s : Finset κ) {f : (ι → ℝ) → κ → ℝ} (h : ∀ i, Expr fun a => f a i) :
    Expr fun a => ∑ i ∈ s, f a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Expr.const (ι := ι) 0)
  | @insert i s hi ih => simpa [Finset.sum_insert hi] using (h i).add ih

-- A finite product of expressions is an expression.
theorem Expr.prod (s : Finset κ) {f : (ι → ℝ) → κ → ℝ} (h : ∀ i, Expr fun a => f a i) :
    Expr fun a => ∏ i ∈ s, f a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Expr.const (ι := ι) 1)
  | @insert i s hi ih => simpa [Finset.prod_insert hi] using (h i).mul ih

-- Equality of expressions has an existential certificate.
theorem Expr.eq (h : Expr f) (k : Expr g) : Cert fun a => f a = g a := by
  obtain ⟨p, hp⟩ := h.sub k
  exact Cert.congr (P := fun a => expPolyEval p a = 0) (isExpExistential_zeroLocus p)
    (fun a => by rw [← hp, sub_eq_zero])

-- Inequality of expressions has an existential certificate.
theorem Expr.ne (h : Expr f) (k : Expr g) : Cert fun a => f a ≠ g a := by
  have ht : Cert fun a => ∃ w : Unit → ℝ, (f a - g a) * w () = 1 :=
    Cert.witness ((((h.sub k).rename Sum.inl).mul (.coord (.inr ()))).eq (.const 1))
  apply ht.congr; intro a
  exact ⟨fun ⟨w, hw⟩ he => by simp [he] at hw,
    fun he => ⟨fun _ => (f a - g a)⁻¹, mul_inv_cancel₀ (sub_ne_zero.mpr he)⟩⟩

-- Weak order of expressions has an existential certificate.
theorem Expr.le (h : Expr f) (k : Expr g) : Cert fun a => f a ≤ g a := by
  have ht : Cert fun a => ∃ w : Unit → ℝ, g a - f a = w () ^ 2 :=
    Cert.witness (((k.sub h).rename Sum.inl).eq ((Expr.coord (Sum.inr () : ι ⊕ Unit)).pow 2))
  apply ht.congr; intro a
  exact ⟨fun ⟨w, hw⟩ => sub_nonneg.mp (hw.symm ▸ sq_nonneg (w ())),
    fun he => ⟨fun _ => Real.sqrt _, (Real.sq_sqrt (sub_nonneg.mpr he)).symm⟩⟩

-- Strict order of expressions has an existential certificate.
theorem Expr.lt (h : Expr f) (k : Expr g) : Cert fun a => f a < g a :=
  ((h.le k).and (h.ne k)).congr fun _ => lt_iff_le_and_ne.symm

-- A predicate with an existential certificate defines a set with finite traces.
theorem Cert.trace (h : Cert P) : Trace {a | P a} := trace_of_existential h

-- The intersection of two sets with finite traces has finite traces.
private theorem Trace.inter {S T : Set (ι → ℝ)} (h : Trace S) (k : Trace T) : Trace (S ∩ T) := by
  obtain ⟨κ, inst, U, hu, hs⟩ := h
  obtain ⟨μ, inst', V, hv, ht⟩ := k
  refine ⟨κ ⊕ μ, inferInstance, _, (hu.preimage (Sum.map id Sum.inl)).inter
    (hv.preimage (Sum.map id Sum.inr)), fun A ha => ?_⟩
  obtain ⟨s, hs'⟩ := hs A ha
  obtain ⟨t, ht'⟩ := ht A ha
  refine ⟨Sum.elim s t, fun x hx => ?_⟩
  have h₁ : Sum.elim x (Sum.elim s t) ∘ Sum.map id Sum.inl = Sum.elim x s := by
    funext i; cases i <;> rfl
  have h₂ : Sum.elim x (Sum.elim s t) ∘ Sum.map id Sum.inr = Sum.elim x t := by
    funext i; cases i <;> rfl
  simp only [mem_inter_iff, mem_preimage, h₁, h₂, hs' _ hx, ht' _ hx]

-- The union of finitely many sets with finite traces has finite traces.
private theorem trace_any [Finite κ] {P : (ι → ℝ) → κ → Prop} (h : ∀ j, Trace {a | P a j}) :
    Trace {a | ∃ j, P a j} := by
  classical
  let _ := Fintype.ofFinite κ
  suffices ∀ s : Finset κ, Trace {a | ∃ j ∈ s, P a j} by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (Cert.const (ι := ι) False).trace
  | @insert j s _ ih =>
    convert (h j).union ih using 1; ext; simp

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open Set

noncomputable section

variable {ι κ μ : Type} {n m : ℕ} {s : Finset (Fin n)}
  {f g : (ι → ℝ) → Vec n → ℝ} {F : (ι → ℝ) → Vec n → Vec n}

-- Expressions with coefficients in the parameter tuple and exponentials from `s`.
inductive Family (s : Finset (Fin n)) : ((ι → ℝ) → Vec n → ℝ) → Prop
  | param {p : (ι → ℝ) → ℝ} (h : Expr p) : Family s (fun a _ => p a)
  | proj (j : Fin n) : Family s (fun _ x => x j)
  | exp {j : Fin n} (hj : j ∈ s) : Family s (fun _ x => Real.exp (x j))
  | add {f g : (ι → ℝ) → Vec n → ℝ} (hf : Family s f) (hg : Family s g) :
      Family s (fun a x => f a x + g a x)
  | mul {f g : (ι → ℝ) → Vec n → ℝ} (hf : Family s f) (hg : Family s g) :
      Family s (fun a x => f a x * g a x)

-- Every family has a degree bound independent of the parameter.
private theorem Family.bound (h : Family s f) : ∃ d, ∀ a, Cost s d (f a) := by
  induction h with
  | param h => exact ⟨0, fun _ => .const _⟩
  | proj j => exact ⟨1, fun _ => .proj _⟩
  | exp hj => exact ⟨1, fun _ => .exp hj⟩
  | add _ _ ih jh =>
    obtain ⟨d, hd⟩ := ih; obtain ⟨e, he⟩ := jh
    exact ⟨max d e, fun a => ((hd a).mono (le_max_left _ _)).add ((he a).mono (le_max_right _ _))⟩
  | mul _ _ ih jh =>
    obtain ⟨d, hd⟩ := ih; obtain ⟨e, he⟩ := jh
    exact ⟨d + e, fun a => (hd a).mul (he a)⟩

-- Every member of the family is continuously differentiable.
private theorem Family.smooth (h : Family s f) (a : ι → ℝ) : ContDiff ℝ 1 (f a) := by
  obtain ⟨_, hd⟩ := h.bound; exact (hd a).smooth

-- Every member of the family is differentiable.
theorem Family.diff (h : Family s f) (a : ι → ℝ) : Differentiable ℝ (f a) :=
  (h.smooth a).differentiable one_ne_zero

-- A constant family is represented by a coefficient.
theorem Family.const (c : ℝ) : Family (ι := ι) s (fun _ _ => c) := .param (.const c)

-- A difference of two families uses the same exponential variables.
theorem Family.sub (h : Family s f) (k : Family s g) : Family s (fun a x => f a x - g a x) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using h.add ((Family.const (-1)).mul k)

-- Powers preserve the set of exponential variables.
theorem Family.pow (h : Family s f) (d : ℕ) : Family s (fun a x => f a x ^ d) := by
  induction d with
  | zero => simpa using (Family.const (ι := ι) (s := s) 1)
  | succ d ih => simpa [pow_succ] using ih.mul h

-- A sum of families with the same exponential variables is another such family.
theorem Family.sum (t : Finset κ) {p : (ι → ℝ) → Vec n → κ → ℝ}
    (h : ∀ i, Family s fun a x => p a x i) : Family s (fun a x => ∑ i ∈ t, p a x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (Family.const (ι := ι) (s := s) 0)
  | @insert i t hi ih => simpa [Finset.sum_insert hi] using (h i).add ih

-- A product of families with the same exponential variables is another such family.
private theorem Family.prod (t : Finset κ) {p : (ι → ℝ) → Vec n → κ → ℝ}
    (h : ∀ i, Family s fun a x => p a x i) : Family s (fun a x => ∏ i ∈ t, p a x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (Family.const (ι := ι) (s := s) 1)
  | @insert i t hi ih => simpa [Finset.prod_insert hi] using (h i).mul ih

-- A matrix determinant is represented using the same exponential variables as its entries.
theorem Family.det {A : (ι → ℝ) → Vec n → Matrix (Fin m) (Fin m) ℝ}
    (h : ∀ i j, Family s fun a x => A a x i j) : Family s (fun a x => (A a x).det) := by
  simp only [Matrix.det_apply']
  apply Family.sum; intro σ
  apply (Family.const _).mul
  apply Family.prod; intro i; exact h _ _

-- Pulling back parameter coordinates preserves the family.
theorem Family.rename (h : Family s f) (σ : ι → κ) :
    Family s (fun a : κ → ℝ => f (a ∘ σ)) := by
  induction h with
  | param h => exact .param (h.rename σ)
  | proj j => exact .proj _
  | exp hj => exact .exp hj
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh

-- Evaluating all free variables at coordinates gives an expression.
theorem Family.eval (h : Family s f) (σ : ι → κ) (τ : Fin n → κ) :
    Expr fun a : κ → ℝ => f (a ∘ σ) (a ∘ τ) := by
  induction h with
  | param h => exact h.rename σ
  | proj j => exact .coord (τ j)
  | exp hj => exact .exp (τ _)
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh

-- Evaluation on a fixed tuple gives an expression in the parameters alone.
theorem Family.specialize (h : Family s f) (x : Vec n) : Expr fun a => f a x := by
  induction h with
  | param h => exact h
  | proj j => exact .const _
  | exp hj => exact .const _
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh

-- One exponential becomes a free variable after lifting its graph.
theorem Family.remove (h : Family s f) (i : Fin n) : ∃ g : (ι → ℝ) → Vec (n + 1) → ℝ,
    Family (shift (s.erase i)) g ∧ ∀ a x, g a (liftExp i x) = f a x := by
  induction h with
  | param h => exact ⟨_, .param h, fun _ _ => rfl⟩
  | proj j => exact ⟨_, .proj j.succ, fun _ _ => Fin.cons_succ _ _ _⟩
  | @exp j hj =>
    by_cases he : j = i
    · subst j; exact ⟨_, .proj 0, fun _ _ => rfl⟩
    exact ⟨_, .exp (Finset.mem_image_of_mem Fin.succ (Finset.mem_erase.mpr ⟨he, hj⟩)),
      fun a x => by simp [liftExp]⟩
  | add _ _ ih jh =>
    obtain ⟨g, hg, he⟩ := ih; obtain ⟨g', hg', he'⟩ := jh
    exact ⟨_, hg.add hg', by simp [he, he']⟩
  | mul _ _ ih jh =>
    obtain ⟨g, hg, he⟩ := ih; obtain ⟨g', hg', he'⟩ := jh
    exact ⟨_, hg.mul hg', by simp [he, he']⟩

-- Directional differentiation uses no new exponential variable.
theorem Family.direction (h : Family s f) (v : Vec n) :
    Family s (fun a x => fderiv ℝ (f a) x v) := by
  induction h with
  | param h => simpa using (Family.const (ι := ι) (s := s) 0)
  | proj j =>
    simp only [(hasFDerivAt_apply j _ (𝕜 := ℝ) (F' := fun _ : Fin n => ℝ)).fderiv]
    exact .const _
  | @exp j hj =>
    have he : ∀ x : Vec n, fderiv ℝ (fun z : Vec n => Real.exp (z j)) x v =
        v j * Real.exp (x j) := by
      intro x; rw [((hasFDerivAt_apply j x (𝕜 := ℝ)).exp).fderiv]; simp [mul_comm]
    simp_rw [he]; exact (Family.const _).mul (.exp hj)
  | @add f g hf hg ih jh =>
    have he : ∀ a x, fderiv ℝ (fun z => f a z + g a z) x v =
        fderiv ℝ (f a) x v + fderiv ℝ (g a) x v := by
      intro a x; change fderiv ℝ (f a + g a) x v = _
      rw [((hf.diff a x).hasFDerivAt.add (hg.diff a x).hasFDerivAt).fderiv]; rfl
    simp_rw [he]; exact ih.add jh
  | @mul f g hf hg ih jh =>
    have he : ∀ a x, fderiv ℝ (fun z => f a z * g a z) x v =
        f a x * fderiv ℝ (g a) x v + fderiv ℝ (f a) x v * g a x := by
      intro a x; change fderiv ℝ (f a * g a) x v = _
      rw [((hf.diff a x).hasFDerivAt.mul (hg.diff a x).hasFDerivAt).fderiv]; simp [mul_comm]
    simp_rw [he]; exact (hf.mul jh).add (ih.mul hg)

-- A finite system of families has a common degree bound.
theorem system_bound {G : (ι → ℝ) → Vec n → Vec m} (h : ∀ j, Family s fun a x => G a x j) :
    ∃ d, ∀ a j, Cost s d (fun x => G a x j) := by
  choose d hd using fun j => (h j).bound
  exact ⟨Finset.univ.sup d, fun a j => (hd j a).mono (Finset.le_sup (f := d) (Finset.mem_univ j))⟩

-- The simple zeros of the members of a family of square systems are finite in number, with a common
-- bound.
theorem family_finite (h : ∀ j, Family s fun a x => F a x j) :
    ∃ N : ℕ, ∀ a, (SimpleZeros (F a)).Finite ∧ (SimpleZeros (F a)).ncard ≤ N := by
  obtain ⟨d, hd⟩ := system_bound h
  refine ⟨rootBound s.card n d, fun a => ?_⟩
  have hb := simple_bound (s := s) rfl d (F a) (hd a)
  have hf := finite_of_encard_le_coe hb
  exact ⟨hf, by exact_mod_cast (hf.cast_ncard_eq.trans_le hb)⟩

-- The Jacobian determinant of a square system is represented by a family.
private theorem family_jac (h : ∀ j, Family s fun a x => F a x j) :
    Family s fun a x => detJac (F a) x := by
  apply Family.det (A := fun a => jac (F a)); intro i j
  have hd : ∀ a, Differentiable ℝ (F a) := fun a => differentiable_pi.mpr fun l => (h l).diff a
  simp only [jacobian, LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]
  simpa only [fderiv_coord (hd _)] using (h i).direction (Pi.single j 1)

-- Testing a simple root at a chosen coordinate tuple admits certificates for both answers.
theorem root_decision (h : ∀ j, Family s fun a x => F a x j) (σ : ι → κ) (τ : Fin n → κ) :
    Decision fun a : κ → ℝ => a ∘ τ ∈ SimpleZeros (F (a ∘ σ)) := by
  have he : Cert fun a : κ → ℝ => ∀ j, F (a ∘ σ) (a ∘ τ) j = 0 :=
    Cert.all fun j => ((h j).eval σ τ).eq (.const _)
  have hn : Cert fun a : κ → ℝ => ∃ j, F (a ∘ σ) (a ∘ τ) j ≠ 0 :=
    Cert.any fun j => ((h j).eval σ τ).ne (.const _)
  have hj := (family_jac h).eval σ τ
  constructor
  · exact (he.and (hj.ne (.const 0))).congr (by simp [SimpleZeros, detJac_eq, funext_iff])
  · exact (hn.or (hj.eq (.const 0))).congr (by
      intro a
      simp only [SimpleZeros, mem_ofPred_eq, detJac_eq, funext_iff, Pi.zero_apply, not_and_or,
        not_forall, ne_eq, not_not])

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open Set

noncomputable section

variable {ι : Type} {n : ℕ} {s : Finset (Fin n)} {F : (ι → ℝ) → Vec n → Vec n}
  {S T : (ι → ℝ) → Set (Vec n)}

-- For each `k`, the parameters whose fibre has `ncard` equal to `k` form a set with finite traces
-- (infinite fibres have `ncard` zero).
def Counted (S : (ι → ℝ) → Set (Vec n)) := ∀ k : ℕ, Trace {a | (S a).ncard = k}

-- In families of square systems with exponentials at `r` coordinates and finitely many parameters,
-- the number of simple zeros is `Counted`.
def RootTrace (r : ℕ) := ∀ {ι : Type} [Finite ι] {n : ℕ} {s : Finset (Fin n)}, s.card = r →
  ∀ F : (ι → ℝ) → Vec n → Vec n, (∀ j, Family s fun a x => F a x j) →
    Counted (fun a => SimpleZeros (F a))

private theorem cardinal_iff {S : Set (Vec n)} (hf : S.Finite) (k : ℕ) :
    k ≤ S.ncard ↔ ∃ w : Fin k × Fin n → ℝ,
      (∀ i, (fun j => w (i, j)) ∈ S) ∧ ∀ i i', i = i' ∨ ∃ j, w (i, j) ≠ w (i', j) := by
  classical
  let _ := hf.fintype
  have he : k ≤ S.ncard ↔ Nonempty (Fin k ↪ S) := by
    rw [Function.Embedding.nonempty_iff_card_le, Fintype.card_fin]; exact Iff.rfl.trans
      (by rw [show S.ncard = Fintype.card S by exact Nat.card_eq_fintype_card])
  rw [he]
  constructor
  · rintro ⟨e⟩
    refine ⟨fun ij => (e ij.1).val ij.2, fun i => (e i).property, fun i i' => ?_⟩
    by_cases h : i = i'
    · exact Or.inl h
    · exact Or.inr (Function.ne_iff.mp (fun he => h (e.injective (Subtype.ext he))))
  · rintro ⟨w, hw, he⟩
    refine ⟨⟨fun i => ⟨fun j => w (i, j), hw i⟩, fun i i' h => ?_⟩⟩
    exact (he i i').resolve_right fun ⟨j, hj⟩ => hj (congrArg (fun z : S => z.val j) h)

private theorem many_roots (hf : ∀ a, (S a).Finite)
    (hs : Cert fun z : ι ⊕ Fin n → ℝ => z ∘ Sum.inr ∈ S (z ∘ Sum.inl)) (k : ℕ) :
    Cert fun a => k ≤ (S a).ncard := by
  let τ := fun i : Fin k => Sum.map (id : ι → ι) (fun j : Fin n => (i, j))
  have hw : Cert fun a => ∃ w : Fin k × Fin n → ℝ,
      (∀ i, (fun j => w (i, j)) ∈ S a) ∧ ∀ i i', i = i' ∨ ∃ j, w (i, j) ≠ w (i', j) := by
    apply Cert.witness; apply Cert.and
    · apply Cert.all; intro i; exact hs.rename (τ i)
    · apply Cert.all; intro i; apply Cert.all; intro j; apply Cert.or
      · exact Cert.const _
      · apply Cert.any; intro l
        exact (Expr.coord (Sum.inr (i, l) : ι ⊕ Fin k × Fin n)).ne (.coord (Sum.inr (j, l)))
  exact hw.congr fun a => (cardinal_iff (hf a) k).symm

-- For `Counted` finite fibres of bounded size, if membership in the fibre has an existential
-- certificate, and membership in the mark and in its complement both have one, then the marked
-- parts of the fibres are `Counted`.
private theorem Counted.mark (h : Counted S) (hs : Cert fun z : ι ⊕ Fin n → ℝ =>
    z ∘ Sum.inr ∈ S (z ∘ Sum.inl)) {N : ℕ} (hf : ∀ a, (S a).Finite ∧ (S a).ncard ≤ N)
    (ht : Decision fun z : ι ⊕ Fin n → ℝ => z ∘ Sum.inr ∈ T (z ∘ Sum.inl)) :
    Counted (fun a => S a ∩ T a) := by
  intro k
  have h₁ := many_roots (S := fun a => S a ∩ T a) (fun a => (hf a).1.inter_of_left _)
    (hs.and ht.1) k
  have h₂ := many_roots (S := fun a => S a \ T a) (fun a => (hf a).1.sdiff) (hs.and ht.2)
  have he : {a | (S a ∩ T a).ncard = k} = {a | ∃ j : Fin (N + 1), (S a).ncard = k + j.val ∧
      k ≤ (S a ∩ T a).ncard ∧ j.val ≤ (S a \ T a).ncard} := by
    ext a
    have hadd := ncard_inter_add_ncard_sdiff_eq_ncard (S a) (T a) (hf a).1
    have hb := (hf a).2
    constructor
    · intro ha; change (S a ∩ T a).ncard = k at ha
      exact ⟨⟨(S a \ T a).ncard, by omega⟩, by simp only; omega, ha.ge, le_rfl⟩
    · rintro ⟨j, hj, hj₁, hj₂⟩; exact show (S a ∩ T a).ncard = k by omega
  change Trace {a | (S a ∩ T a).ncard = k}
  rw [he]; apply trace_any; intro j
  exact (h _).inter (h₁.trace.inter (h₂ j.val).trace)

-- If the simple zeros of a family are `Counted`, so are those satisfying a mark, when membership in
-- the mark and in its complement both have existential certificates.
theorem marked_roots (h : ∀ j, Family s fun a x => F a x j)
    (hc : Counted fun a => SimpleZeros (F a))
    (ht : Decision fun z : ι ⊕ Fin n → ℝ => z ∘ Sum.inr ∈ T (z ∘ Sum.inl)) :
    Counted (fun a => SimpleZeros (F a) ∩ T a) := by
  obtain ⟨_, hf⟩ := family_finite h
  exact hc.mark (root_decision h Sum.inl Sum.inr).1 hf ht

-- For `Counted` families `S` and `T` with a uniform bound on the `ncard` of the fibres of `T`, the
-- parameters with `(S a).ncard = k + (T a).ncard` form a set with finite traces.
theorem counted_difference (h : Counted S) (h' : Counted T) {N : ℕ}
    (hb : ∀ a, (T a).ncard ≤ N) (k : ℕ) : Trace {a | (S a).ncard = k + (T a).ncard} := by
  have he : {a | (S a).ncard = k + (T a).ncard} =
      {a | ∃ j : Fin (N + 1), (S a).ncard = k + j.val ∧ (T a).ncard = j.val} := by
    ext a; exact ⟨fun ha => ⟨⟨_, Nat.lt_succ_of_le (hb a)⟩, ha, rfl⟩,
      fun ⟨_, h₁, h₂⟩ => by simp only [mem_ofPred_eq, h₁, h₂]⟩
  rw [he]; apply trace_any; intro j; exact (h _).inter (h' _)

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open Set Filter Topology MvPolynomial

noncomputable section

variable {ι κ : Type} {n : ℕ} {p : (ι → ℝ) → Vec n → ℝ}

private def critMap (p : Vec n → ℝ) (ε : ℝ) (x : Vec n) :=
  fun j => ε * x j + p x * fderiv ℝ p x (Pi.single j 1)

private theorem crit_eq {p : Vec n → ℝ} {d : ℕ} (hp : Cost Finset.univ d p) {x a : Vec n} {ε : ℝ}
    (h : IsLocalMin (fun y => ε * sumSq (y - a) + p y ^ 2) x) : critMap p ε x = ε • a := by
  obtain ⟨P, hP⟩ := hp.exists_expPoly
  have he : p = fun y => expPolyEval P y := funext hP
  subst p
  funext j
  simp only [critMap, expPoly_direction]
  have h₀ := grad_eq_of_isLocalMin P ε a x h j
  rw [expPolyEval_mul] at h₀
  exact h₀

private theorem crit_sample {p : Vec n → ℝ} {B : ℝ} (hp : Continuous p)
    (hb : 0 < B) (hy : (∃ x, p x = 0) → ∃ x, p x = 0 ∧ 2 * sumSq x + 3 < B) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a : Vec n, sumSq a ≤ 1 →
      ((∃ x, p x = 0) → ∃ z, sumSq z < 2 * B + 2 ∧ p z ^ 2 < ε * B ∧
        IsLocalMin (fun y => ε * sumSq (y - a) + p y ^ 2) z) ∧
      (∀ z, sumSq z < 2 * B + 2 → p z ^ 2 < ε * B → ∃ x, p x = 0) := by
  let K := {x : Vec n | sumSq x ≤ 2 * B + 2}
  have hk : IsCompact K := by
    simpa only [univ_inter] using isCompact_sumSq_le (n := n) isClosed_univ (2 * B + 2)
  have hn : K.Nonempty := ⟨0, by simp [K, sumSq]; linarith⟩
  by_cases he : ∃ x, p x = 0
  · obtain ⟨x, hx, hxb⟩ := hy he
    have hxk : x ∈ K := by change sumSq x ≤ _; linarith
    filter_upwards [self_mem_nhdsWithin] with ε hε
    change 0 < ε at hε
    intro a ha
    refine ⟨fun _ => ?_, fun _ _ _ => he⟩
    let f := fun y => ε * sumSq (y - a) + p y ^ 2
    have hf : Continuous f := (continuous_const.mul (continuous_sumSq.comp
      (continuous_id.sub continuous_const))).add (hp.pow 2)
    obtain ⟨z, hz, hmin⟩ := hk.exists_isMinOn hn hf.continuousOn
    have h₁ : f z < ε * B := by
      apply lt_of_le_of_lt (hmin hxk)
      simp only [f, hx, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      exact mul_lt_mul_of_pos_left (by linarith [sumSq_sub_le x a]) hε
    have h₂ : sumSq z < 2 * B + 2 := by
      have h₃ := (mul_lt_mul_iff_right₀ hε).mp
        ((le_add_of_nonneg_right (sq_nonneg (p z)) : ε * sumSq (z - a) ≤ f z).trans_lt h₁)
      linarith [sumSq_le_sub z a]
    refine ⟨z, h₂, (le_add_of_nonneg_left (mul_nonneg hε.le (sumSq_nonneg _))).trans_lt h₁, ?_⟩
    filter_upwards [(isOpen_lt continuous_sumSq continuous_const).mem_nhds h₂] with y hy
    exact hmin (show y ∈ K from le_of_lt hy)
  · obtain ⟨x, hx, hmin⟩ := hk.exists_isMinOn hn (hp.pow 2).continuousOn
    have hp₀ : 0 < p x ^ 2 := sq_pos_of_ne_zero (fun h => he ⟨x, h⟩)
    filter_upwards [Ioo_mem_nhdsGT (div_pos hp₀ hb)] with ε hε
    intro a ha
    refine ⟨fun h => (he h).elim, fun z hz hz' => ?_⟩
    exact ((hmin (show z ∈ K from hz.le)).not_gt (hz'.trans ((lt_div_iff₀ hb).mp hε.2))).elim

private abbrev Extra (n : ℕ) := Fin n ⊕ Fin 2

private def perturbed (p : (ι → ℝ) → Vec n → ℝ) (z : ι ⊕ Extra n → ℝ) (x : Vec n) :=
  critMap (p (z ∘ Sum.inl)) (z (.inr (.inr 0))) x - (fun j => z (.inr (.inl j)))

private def small (p : (ι → ℝ) → Vec n → ℝ) (z : ι ⊕ Extra n → ℝ) :=
  {x | sumSq x < 2 * z (.inr (.inr 1)) + 2 ∧
    p (z ∘ Sum.inl) x ^ 2 < z (.inr (.inr 0)) * z (.inr (.inr 1))}

private theorem perturb_family (hp : Family Finset.univ p) (j : Fin n) :
    Family Finset.univ (fun z x => perturbed p z x j) := by
  simp only [perturbed, critMap, Pi.sub_apply]
  exact (((Family.param (Expr.coord _)).mul (Family.proj j)).add
    ((hp.rename Sum.inl).mul ((hp.direction _).rename Sum.inl))).sub (.param (.coord _))

private theorem small_decision (hp : Family Finset.univ p) :
    Decision fun z : (ι ⊕ Extra n) ⊕ Fin n → ℝ => z ∘ Sum.inr ∈ small p (z ∘ Sum.inl) := by
  let E := (ι ⊕ Extra n) ⊕ Fin n
  have hx : Expr fun z : E → ℝ => sumSq (z ∘ Sum.inr) := by
    unfold sumSq; apply Expr.sum; intro j; exact (Expr.coord (Sum.inr j : E)).pow _
  have hB := Expr.coord (Sum.inl (Sum.inr (Sum.inr 1)) : E)
  have he := Expr.coord (Sum.inl (Sum.inr (Sum.inr 0)) : E)
  have hR := ((Expr.const 2).mul hB).add (.const 2)
  have ht := he.mul hB
  have hq := (hp.eval (fun j => Sum.inl (Sum.inl j) : ι → E) Sum.inr).pow 2
  refine ⟨(hx.lt hR).and (hq.lt ht), ((hR.le hx).or (ht.le hq)).congr ?_⟩
  intro z; simp only [small, mem_ofPred_eq, not_and_or, not_lt, Function.comp_def]

private theorem perturb_equiv (hp : Family Finset.univ p) {A : Set (ι → ℝ)} (hf : A.Finite) :
    ∃ t : Extra n → ℝ, ∀ a ∈ A, (∃ x, p a x = 0) ↔
      (SimpleZeros (perturbed p (Sum.elim a t)) ∩ small p (Sum.elim a t)).Nonempty := by
  classical
  let W := {a ∈ A | ∃ x, p a x = 0}
  choose! x hx using fun a (ha : a ∈ W) => ha.2
  obtain ⟨M, hM⟩ := (hf.image fun a => 2 * sumSq (x a) + 3).bddAbove
  let B := max M 0 + 1
  have hb : 0 < B := by unfold B; positivity
  have hev := hf.eventually_all.mpr (fun a ha => crit_sample (hp.diff a).continuous hb
    (fun he => ⟨x a, hx a ⟨ha, he⟩, lt_of_le_of_lt (hM (mem_image_of_mem _ ha))
      (by unfold B; linarith [le_max_left M 0])⟩))
  obtain ⟨ε, hε, h⟩ := ((show ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε from self_mem_nhdsWithin).and hev).exists
  obtain ⟨d, hd⟩ := hp.bound
  let Φ := fun a => critMap (p a) ε
  have hΦ : ∀ a, Differentiable ℝ (Φ a) := by
    intro a; apply differentiable_pi.mpr; intro j
    exact (((Cost.proj (s := Finset.univ) j).const_mul ε).diff.add
      ((hd a).diff.mul ((hd a).direction (Pi.single j 1)).diff))
  obtain ⟨b, hb', hr⟩ := common_regular hf Φ hΦ hε
  let t := Sum.elim (ε • b) ![ε, B]
  refine ⟨t, fun a ha => ?_⟩
  have he : perturbed p (Sum.elim a t) = fun x => Φ a x - ε • b := rfl
  constructor
  · intro hn
    obtain ⟨z, hz, hz', hm⟩ := (h a ha b hb').1 hn
    have heq : Φ a z = ε • b := crit_eq (hd a) hm
    refine ⟨z, ⟨?_, ?_⟩, hz, hz'⟩
    · rw [he]; exact sub_eq_zero.mpr heq
    · rw [he, ((hΦ a z).hasFDerivAt.sub_const (ε • b)).fderiv]
      exact hr a ha z heq
  · rintro ⟨z, _, hz, hz'⟩; exact (h a ha b hb').2 z hz hz'

-- For finitely many parameters, if `RootTrace n` holds, the parameters where a family of functions
-- of `n` variables has no zero form a set with finite traces.
private theorem no_root_trace [Finite ι] (hr : RootTrace n) (hp : Family Finset.univ p) :
    Trace {a | ¬ ∃ x, p a x = 0} := by
  have h := perturb_family hp
  have hc := marked_roots h (hr (by simp) _ h) (T := small p) (small_decision hp)
  obtain ⟨N, hN⟩ := family_finite h
  apply trace_flatten (hc 0)
  intro A hf
  obtain ⟨t, ht⟩ := perturb_equiv hp hf
  refine ⟨t, fun a ha => ?_⟩
  simp only [mem_ofPred_eq, ht a ha, not_nonempty_iff_eq_empty,
    ncard_eq_zero ((hN (Sum.elim a t)).1.inter_of_left _)]

private theorem eval_family (P : MvPolynomial ((ι ⊕ Fin n) ⊕ (ι ⊕ Fin n)) ℝ) :
    Family Finset.univ fun a x => expPolyEval P (Sum.elim a x) := by
  let f := fun (a : ι → ℝ) (x : Vec n) => Sum.elim (Sum.elim a x) (Real.exp ∘ Sum.elim a x)
  have h : ∀ i, Family Finset.univ fun a x => f a x i := by
    rintro ((i|i)|(i|i))
    · exact .param (.coord i)
    · exact .proj i
    · exact .param (.exp i)
    · exact .exp (Finset.mem_univ _)
  change Family _ (fun a x => eval (f a x) P)
  have he : ∀ a x, eval (f a x) P = ∑ v ∈ P.support, P.coeff v *
      v.prod (fun i k => f a x i ^ k) := by
    intro a x; conv_lhs => rw [P.as_sum]
    simp only [map_sum, eval_monomial]
  simp_rw [he]; apply Family.sum; intro v; apply (Family.const _).mul
  unfold Finsupp.prod; apply Family.prod; intro i; exact (h i).pow _

-- The finite-trace complement principle follows from the simple-root counting principle.
theorem traceComplement_of_rootTrace (hr : ∀ n, RootTrace n) : TraceComplement := by
  intro ι inst S hs
  obtain ⟨κ, hκ, P, rfl⟩ := hs
  let e := Fintype.equivFin κ
  have h := no_root_trace (hr _) (eval_family (renameExp (Sum.map id e) P))
  convert h using 1
  ext a
  simp only [mem_compl_iff, mem_ofPred_eq, expPolyEval_renameExp]
  apply not_congr
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x ∘ e.symm, ?_⟩
    have he : Sum.elim a (x ∘ e.symm) ∘ Sum.map id e = Sum.elim a x := by
      funext i; cases i <;> simp
    rwa [he]
  · rintro ⟨x, hx⟩
    refine ⟨x ∘ e, ?_⟩
    have he : Sum.elim a (x ∘ e) = Sum.elim a x ∘ Sum.map id e := by funext i; cases i <;> rfl
    rwa [he]

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

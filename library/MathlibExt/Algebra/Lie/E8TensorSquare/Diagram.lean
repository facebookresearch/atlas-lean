/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Lie.E8TensorSquare.BlockForms
public import MathlibExt.Algebra.Lie.E8TensorSquare.InvariantForm

/-!
# Products of forms on six arguments

Products of the forms of `BlockForms` and of the invariant form, whose arguments are among six
vectors of the adjoint module and brackets of two of them, with an integer evaluation on root
vectors.
-/

@[expose] public section

open Module Set Function
open MathlibExt.GroupTheory.ExceptionalLieTensorSquareWanted.RepresentationTheory

attribute [local instance 100] LieRing.ofAssociativeRing
-- The enveloping algebra acts on tensor products through the Lie bracket, not on the left factor.
attribute [-instance] IsScalarTower.to_smulCommClass IsScalarTower.to_smulCommClass'

namespace MathlibExt.Algebra.Lie.E8TensorSquare

/-! ### Forms on six arguments -/

/-- A form of weight `ν` linear in the arguments in `S` alone and killed by the lowering
generators. -/
structure GoodOn (S : Finset (Fin 6)) (ν : Q) (f : (Fin 6 → Ad) → ℂ) : Prop where
  /-- The form does not depend on the arguments outside `S`. -/
  dep : ∀ t, ∀ j ∉ S, ∀ x, f (update t j x) = f t
  /-- The form is additive in every argument in `S`. -/
  add : ∀ t, ∀ j ∈ S, ∀ x y, f (update t j (x + y)) = f (update t j x) + f (update t j y)
  /-- The form is homogeneous in every argument in `S`. -/
  smul : ∀ t, ∀ j ∈ S, ∀ (c : ℂ) x, f (update t j (c • x)) = c * f (update t j x)
  /-- Applying `gen g` to each argument in turn and summing multiplies the form by `chi ν g`. -/
  act : ∀ g t, ∑ j ∈ S, f (update t j (gen g (t j))) = chi ν g * f t

private theorem GoodOn.one : GoodOn ∅ 0 (fun _ => 1) where
  dep _ _ _ _ := rfl
  add _ j hj := absurd hj (Finset.notMem_empty j)
  smul _ j hj := absurd hj (Finset.notMem_empty j)
  act g t := by rcases g with i | i <;> simp [chi, ip, B]

private theorem GoodOn.mul {S S' : Finset (Fin 6)} {ν ν' : Q} {f f' : (Fin 6 → Ad) → ℂ}
    (h : GoodOn S ν f) (h' : GoodOn S' ν' f') (hd : Disjoint S S') :
    GoodOn (S ∪ S') (ν + ν') (fun t => f t * f' t) where
  dep t j hj x := by
    rw [Finset.mem_union, not_or] at hj
    simp only [h.dep t j hj.1, h'.dep t j hj.2]
  add t j hj x y := by
    rcases Finset.mem_union.1 hj with hj | hj
    · have h2 := h'.dep t j (Finset.disjoint_left.1 hd hj)
      simp only [h.add t j hj, h2, add_mul]
    · have h2 := h.dep t j (Finset.disjoint_right.1 hd hj)
      simp only [h'.add t j hj, h2, mul_add]
  smul t j hj c x := by
    rcases Finset.mem_union.1 hj with hj | hj
    · have h2 := h'.dep t j (Finset.disjoint_left.1 hd hj)
      simp only [h.smul t j hj, h2, mul_assoc]
    · have h2 := h.dep t j (Finset.disjoint_right.1 hd hj)
      simp only [h'.smul t j hj, h2]; ring
  act g t := by
    rw [Finset.sum_union hd]
    have h1 : ∑ j ∈ S, f (update t j (gen g (t j))) * f' (update t j (gen g (t j))) =
        (chi ν g * f t) * f' t := by
      rw [← h.act, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [h'.dep t j (Finset.disjoint_left.1 hd hj)]
    have h2 : ∑ j ∈ S', f (update t j (gen g (t j))) * f' (update t j (gen g (t j))) =
        f t * (chi ν' g * f' t) := by
      rw [← h'.act, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [h.dep t j (Finset.disjoint_right.1 hd hj)]
    rw [h1, h2, chi_add]
    ring

/-- An argument of a form: one of six vectors, or the bracket of two of them. -/
inductive Argument
  /-- The vector at `i`. -/
  | one (i : Fin 6)
  /-- The bracket of the vectors at `i` and `j`. -/
  | br (i j : Fin 6)

namespace Argument

/-- The indices of the vectors that an argument uses. -/
def slots : Argument → Finset (Fin 6)
  | one i => {i}
  | br i j => {i, j}

/-- An argument is well formed if it is not the bracket of a vector with itself. -/
def wf : Argument → Prop
  | one _ => True
  | br i j => i ≠ j

/-- Well-formedness of an argument is decidable. -/
instance instDecidablePredWf : DecidablePred wf :=
  fun a => by cases a <;> unfold wf <;> infer_instance

-- The value of an argument.
private noncomputable def val : Argument → (Fin 6 → Ad) → Ad
  | one i, t => t i
  | br i j, t => adm (t i) (t j)

/-- The sign of an argument on root vectors: `1` for a vector, a value of `epsZ` for a bracket. -/
def sgn : Argument → (Fin 6 → ℤ × Q) → ℤ
  | one _, _ => 1
  | br i j, r => epsZ (r i).2 (r j).2

/-- The root, with its code, of an argument evaluated on root vectors. -/
def root : Argument → (Fin 6 → ℤ × Q) → ℤ × Q
  | one i, r => r i
  | br i j, r => cadd (r i) (r j)

private theorem root_cq (a : Argument) (r : Fin 6 → Q) :
    a.root (fun j => cq (r j)) = cq (a.root fun j => cq (r j)).2 := by
  cases a with
  | one i => rfl
  | br i i' => simp only [root, cadd_cq]; rfl

private theorem val_dep (a : Argument) (t : Fin 6 → Ad) {j : Fin 6} (hj : j ∉ a.slots) (x : Ad) :
    a.val (update t j x) = a.val t := by
  cases a with
  | one i =>
    simp only [slots, Finset.mem_singleton] at hj
    simp only [val, update_of_ne (Ne.symm hj)]
  | br i i' =>
    simp only [slots, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp only [val, update_of_ne (Ne.symm hj.1), update_of_ne (Ne.symm hj.2)]

private theorem val_add {a : Argument} (ha : a.wf) (t : Fin 6 → Ad) {j : Fin 6} (hj : j ∈ a.slots)
    (x y : Ad) : a.val (update t j (x + y)) = a.val (update t j x) + a.val (update t j y) := by
  cases a with
  | one i =>
    simp only [slots, Finset.mem_singleton] at hj
    subst hj; simp only [val, update_self]
  | br i i' =>
    simp only [wf] at ha
    simp only [slots, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · simp only [val, update_self, update_of_ne (Ne.symm ha), map_add, LinearMap.add_apply]
    · simp only [val, update_self, update_of_ne ha, map_add]

private theorem val_smul {a : Argument} (ha : a.wf) (t : Fin 6 → Ad) {j : Fin 6} (hj : j ∈ a.slots)
    (c : ℂ)
    (x : Ad) : a.val (update t j (c • x)) = c • a.val (update t j x) := by
  cases a with
  | one i =>
    simp only [slots, Finset.mem_singleton] at hj
    subst hj; simp only [val, update_self]
  | br i i' =>
    simp only [wf] at ha
    simp only [slots, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · simp only [val, update_self, update_of_ne (Ne.symm ha), map_smul, LinearMap.smul_apply]
    · simp only [val, update_self, update_of_ne ha, map_smul]

private theorem val_act {a : Argument} (ha : a.wf) (g) (t : Fin 6 → Ad) :
    ∑ j ∈ a.slots, a.val (update t j (gen g (t j))) = gen g (a.val t) := by
  cases a with
  | one i => simp only [slots, Finset.sum_singleton, val, update_self]
  | br i i' =>
    simp only [wf] at ha
    simp only [slots]
    rw [Finset.sum_pair ha]
    simp only [val, update_self, update_of_ne (Ne.symm ha), update_of_ne ha]
    exact (gen_adm g _ _).symm

-- On root vectors an argument is a signed root vector up to a Cartan vector.
private theorem cf_val {a : Argument} {r : Fin 6 → Q} (hr : ∀ j, IsRoot (r j)) (b : Q) :
    cf b (a.val fun j => rvec (r j)) =
      cf b ((a.sgn (fun j => cq (r j)) : ℂ) • rvec (a.root fun j => cq (r j)).2) := by
  cases a with
  | one i => simp only [val, sgn, root, cq, Int.cast_one, one_smul]
  | br i i' => exact adm_rvec_rvec (hr i) (hr i') b

end Argument

-- The composition of an invariant form with arguments using different vectors.
private theorem InvForm.comp {k : ℕ} {ν : Q} {ψ : (Fin k → Ad) → ℂ} (h : InvForm ν ψ)
    {a : Fin k → Argument}
    (ha : ∀ j, (a j).wf) (hd : ∀ j j', j ≠ j' → Disjoint (a j).slots (a j').slots) :
    GoodOn (Finset.univ.biUnion fun j => (a j).slots) ν (fun t => ψ fun j => (a j).val t) := by
  have key : ∀ (t : Fin 6 → Ad) (j : Fin k) (i : Fin 6), i ∈ (a j).slots → ∀ x,
      (fun j' => (a j').val (update t i x)) =
        update (fun j' => (a j').val t) j ((a j).val (update t i x)) := by
    intro t j i hi x
    funext j'
    by_cases hj : j' = j
    · subst hj; rw [update_self]
    · rw [update_of_ne hj]
      exact (a j').val_dep t (Finset.disjoint_left.1 (hd j j' (Ne.symm hj)) hi) x
  refine ⟨fun t i hi x => ?_, fun t i hi x y => ?_, fun t i hi c x => ?_, fun g t => ?_⟩
  · congr 1
    funext j
    refine (a j).val_dep t (fun h' => hi ?_) x
    exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, h'⟩
  · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.1 hi
    simp only [key t j i hj, Argument.val_add (ha j) t hj, h.add]
  · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.1 hi
    simp only [key t j i hj, Argument.val_smul (ha j) t hj, h.smul]
  · rw [Finset.sum_biUnion (fun j _ j' _ hjj' => hd j j' hjj'), ← h.act g]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Argument.val_act (ha j)]
    change _ = h.lin (fun j' => (a j').val t) j _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [key t j i hi]
    rfl

/-! ### Evaluation on root vectors -/

/-- The sum of a function on `Fin n`, defined by structural recursion. -/
def sumFin : (n : ℕ) → (Fin n → ℤ) → ℤ
  | 0, _ => 0
  | n + 1, f => f 0 + sumFin n fun i => f i.succ

private theorem sumFin_eq : ∀ (n : ℕ) (f : Fin n → ℤ), sumFin n f = ∑ i, f i
  | 0, _ => by simp [sumFin]
  | n + 1, f => by rw [sumFin, Fin.sum_univ_succ, sumFin_eq n]

/-- The determinant by expansion along the first column, skipping zero entries. -/
def detFin : (k : ℕ) → (Fin k → Fin k → ℤ) → ℤ
  | 0, _ => 1
  | k + 1, M => sumFin (k + 1) fun i => if M i 0 = 0 then 0 else
      (-1) ^ (i : ℕ) * M i 0 * detFin k (fun a b => M (i.succAbove a) b.succ)

private theorem detFin_eq : ∀ (k : ℕ) (M : Fin k → Fin k → ℤ), detFin k M = (Matrix.of M).det
  | 0, _ => by simp [detFin]
  | k + 1, M => by
    rw [detFin, sumFin_eq, Matrix.det_succ_column_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [Matrix.of_apply, h]; ring
    · rw [detFin_eq k]; rfl

/-- The integral value of `wedge` on root vectors. -/
def wedgeZ (k : ℕ) (r : Fin k → ℤ × Q) : ℤ :=
  detFin k (fun l j => if same (r j) (cq (bt l)) then 1 else 0)

/-- The integral value of `form1` on root vectors. -/
def form1Z (r : Fin 2 → ℤ × Q) : ℤ := QZ (cq (fw 0)) (r 0) (r 1)

/-- The integral value of `form2` on root vectors. -/
def form2Z (r : Fin 3 → ℤ × Q) : ℤ :=
  sumFin 8 fun n =>
    if same (r 2) (cq (be2 n)) then (-1) ^ (n : ℕ) * QZ (cq (mu2 n)) (r 0) (r 1) else 0

/-- The integral value of `form3` on root vectors. -/
def form3Z (r : Fin 4 → ℤ × Q) : ℤ :=
  QZ (cq (fw 0)) (r 0) (r 1) * QZ (cq m1) (r 2) (r 3) -
    QZ (cq m1) (r 0) (r 1) * QZ (cq (fw 0)) (r 2) (r 3)

private theorem wedge_rvec {k : ℕ} (hk : k ≤ 5) (r : Fin k → Q) :
    wedge k (fun j => rvec (r j)) = (wedgeZ k (fun j => cq (r j)) : ℂ) := by
  rw [wedge, wedgeZ, detFin_eq, Int.cast_det]
  congr 1
  ext l j
  have hl : (l : ℕ) ∈ Finset.range 5 := Finset.mem_range.2 (by omega)
  simp only [Matrix.of_apply, Matrix.map_apply, cf_rvec (bt_isRoot l hl), same_cq]
  split_ifs <;> simp

private theorem form1_rvec (r : Fin 2 → Q) :
    form1 (fun j => rvec (r j)) = (form1Z (fun j => cq (r j)) : ℂ) := by
  simp only [form1, form1Z, Qf_rvec]

private theorem form2_rvec (r : Fin 3 → Q) :
    form2 (fun j => rvec (r j)) = (form2Z (fun j => cq (r j)) : ℂ) := by
  simp only [form2, form2Z, Qf_rvec, same_cq, sumFin_eq]
  rw [Fin.sum_univ_eq_sum_range
    (fun n => if r 2 = be2 n then (-1) ^ n * QZ (cq (mu2 n)) (cq (r 0)) (cq (r 1)) else 0) 8]
  push_cast
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [cf_rvec (mu2_norm n hn).2]
  split_ifs <;> simp

private theorem form3_rvec (r : Fin 4 → Q) :
    form3 (fun j => rvec (r j)) = (form3Z (fun j => cq (r j)) : ℂ) := by
  simp only [form3, form3Z, Qf_rvec]
  push_cast
  ring

private theorem wedge_congr {k : ℕ} {x y : Fin k → Ad} (h : ∀ j b, cf b (x j) = cf b (y j)) :
    wedge k x = wedge k y := by simp only [wedge, h]
private theorem form1_congr {x y : Fin 2 → Ad} (h : ∀ j b, cf b (x j) = cf b (y j)) :
    form1 x = form1 y := by simp only [form1, Qf, h]
private theorem form2_congr {x y : Fin 3 → Ad} (h : ∀ j b, cf b (x j) = cf b (y j)) :
    form2 x = form2 y := by simp only [form2, Qf, h]
private theorem form3_congr {x y : Fin 4 → Ad} (h : ∀ j b, cf b (x j) = cf b (y j)) :
    form3 x = form3 y := by simp only [form3, Qf, h]

/-- The kinds of invariant forms of nonzero weight used in the table. -/
inductive FormKind
  /-- The form `wedge k`. -/
  | w (k : Fin 6)
  /-- The form `form1` of weight `ω₁`. -/
  | f1
  /-- The form `form2` of weight `ω₂`. -/
  | f2
  /-- The form `form3` of weight `ω₃`. -/
  | f3

namespace FormKind

/-- The number of arguments of a form. -/
def arity : FormKind → ℕ
  | w k => k
  | f1 => 2
  | f2 => 3
  | f3 => 4

/-- The weight of a form. -/
def wt : FormKind → Q
  | w k => ∑ l : Fin k, bt l
  | f1 => fw 0
  | f2 => fw 1
  | f3 => fw 2

-- The value of a form.
private noncomputable def val : (F : FormKind) → (Fin F.arity → Ad) → ℂ
  | w k => wedge k
  | f1 => form1
  | f2 => form2
  | f3 => form3

/-- The integral value of a form on root vectors. -/
def valZ : (F : FormKind) → (Fin F.arity → ℤ × Q) → ℤ
  | w k => wedgeZ k
  | f1 => form1Z
  | f2 => form2Z
  | f3 => form3Z

private theorem invForm : (F : FormKind) → InvForm F.wt F.val
  | w k => invForm_wedge (Nat.lt_succ_iff.1 k.2)
  | f1 => invForm_form1
  | f2 => invForm_form2
  | f3 => invForm_form3

private theorem val_congr :
    (F : FormKind) → {x y : Fin F.arity → Ad} → (∀ j b, cf b (x j) = cf b (y j)) →
    F.val x = F.val y
  | w _, _, _, h => wedge_congr h
  | f1, _, _, h => form1_congr h
  | f2, _, _, h => form2_congr h
  | f3, _, _, h => form3_congr h

private theorem val_rvec : (F : FormKind) → (r : Fin F.arity → Q) →
    F.val (fun j => rvec (r j)) = (F.valZ (fun j => cq (r j)) : ℂ)
  | w k, r => wedge_rvec (Nat.lt_succ_iff.1 k.2) r
  | f1, r => form1_rvec r
  | f2, r => form2_rvec r
  | f3, r => form3_rvec r

end FormKind

/-- A factor of a form on six vectors: a form of arguments, or the invariant form of two vectors. -/
inductive Factor
  /-- A form with the given arguments. -/
  | frm (F : FormKind) (a : Fin F.arity → Argument)
  /-- The invariant bilinear form of the vectors at `i` and `j`. -/
  | kap (i j : Fin 6)

namespace Factor

/-- The indices of the vectors that a factor uses. -/
def slots : Factor → Finset (Fin 6)
  | frm _ a => Finset.univ.biUnion fun j => (a j).slots
  | kap i j => {i, j}

/-- A factor is well formed if its arguments are and no vector is used twice. -/
def wf : Factor → Prop
  | frm _ a => (∀ j, (a j).wf) ∧ ∀ j j', j ≠ j' → Disjoint (a j).slots (a j').slots
  | kap i j => i ≠ j

/-- Well-formedness of a factor is decidable. -/
instance instDecidablePredWf : DecidablePred wf :=
  fun b => by cases b <;> unfold wf <;> infer_instance

/-- The weight of a factor. -/
def wt : Factor → Q
  | frm F _ => F.wt
  | kap _ _ => 0

-- The value of a factor.
private noncomputable def val : Factor → (Fin 6 → Ad) → ℂ
  | frm F a, t => F.val fun j => (a j).val t
  | kap i j, t => ka (t i) (t j)

/-- The integral value of a factor on root vectors. -/
def valZ : Factor → (Fin 6 → ℤ × Q) → ℤ
  | frm F a, r => if F.valZ (fun j => (a j).root r) = 0 then 0 else
      (∏ j, (a j).sgn r) * F.valZ fun j => (a j).root r
  | kap i j, r => if same (cadd (r i) (r j)) (cq 0) then 1 else 0

private theorem goodOn : (b : Factor) → b.wf → GoodOn b.slots b.wt b.val
  | frm F _, h => F.invForm.comp h.1 h.2
  | kap i j, h => by
    have h' : i ≠ j := h
    refine ⟨fun t k hk x => ?_, fun t k hk x y => ?_, fun t k hk c x => ?_, fun g t => ?_⟩
    · simp only [slots, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp only [val, update_of_ne (Ne.symm hk.1), update_of_ne (Ne.symm hk.2)]
    · simp only [slots, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · simp only [val, update_self, update_of_ne (Ne.symm h'), ka_add_left]
      · simp only [val, update_self, update_of_ne h', ka_add_right]
    · simp only [slots, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · simp only [val, update_self, update_of_ne (Ne.symm h'), ka_smul_left]
      · simp only [val, update_self, update_of_ne h', ka_smul_right]
    · simp only [slots]
      rw [Finset.sum_pair h']
      simp only [val, update_self, update_of_ne (Ne.symm h'), update_of_ne h', wt]
      rw [ka_gen]
      rcases g with i | i <;> simp [chi, ip, B]

private theorem val_rvec : (b : Factor) → {r : Fin 6 → Q} → (∀ j, IsRoot (r j)) →
    b.val (fun j => rvec (r j)) = (b.valZ (fun j => cq (r j)) : ℂ)
  | frm F a, r, hr => by
    simp only [val, valZ]
    have h1 : (fun j => cq ((a j).root fun j => cq (r j)).2) =
        fun j => (a j).root fun j => cq (r j) := funext fun j => ((a j).root_cq r).symm
    rw [F.val_congr (y := fun j => ((a j).sgn (fun j => cq (r j)) : ℂ) •
      rvec ((a j).root fun j => cq (r j)).2) fun j b => Argument.cf_val hr b,
      F.invForm.map_smul_univ, F.val_rvec, h1]
    split_ifs with h
    · rw [h]; simp
    · push_cast; rfl
  | kap i j, r, hr => by
    simp only [val, valZ, cadd_cq, same_cq]
    rw [ka_rvec_rvec (hr i)]
    split_ifs <;> simp

end Factor

/-! ### Products of factors -/

namespace FormProduct

/-- The indices of the vectors that a product of factors uses. -/
def slots : List Factor → Finset (Fin 6)
  | [] => ∅
  | b :: d => b.slots ∪ slots d

/-- A product is well formed if its factors are and use disjoint sets of vectors. -/
def wf : List Factor → Prop
  | [] => True
  | b :: d => b.wf ∧ Disjoint b.slots (slots d) ∧ wf d

/-- Well-formedness of a product is decidable. -/
instance instDecidableWf : (d : List Factor) → Decidable (wf d)
  | [] => inferInstanceAs (Decidable True)
  | b :: d =>
    have := instDecidableWf d
    inferInstanceAs (Decidable (b.wf ∧ Disjoint b.slots (slots d) ∧ wf d))

/-- The weight of a product, the sum of the weights of its factors. -/
def wt : List Factor → Q
  | [] => 0
  | b :: d => b.wt + wt d

/-- The value of a product on six vectors of the adjoint module. -/
@[no_expose]
noncomputable def val : List Factor → (Fin 6 → Ad) → ℂ
  | [], _ => 1
  | b :: d, t => b.val t * val d t

/-- The integral value of a product on root vectors. -/
def valZ : List Factor → (Fin 6 → ℤ × Q) → ℤ
  | [], _ => 1
  | b :: d, r => if b.valZ r = 0 then 0 else b.valZ r * valZ d r

/-- A well-formed product is a good form of its weight on the vectors it uses. -/
theorem goodOn : (d : List Factor) → wf d → GoodOn (slots d) (wt d) (val d)
  | [], _ => GoodOn.one
  | b :: d, h => (b.goodOn h.1).mul (goodOn d h.2.2) h.2.1

/-- The value of a product on root vectors is the cast of the integer `FormProduct.valZ`. -/
theorem val_rvec : (d : List Factor) → {r : Fin 6 → Q} → (∀ j, IsRoot (r j)) →
    val d (fun j => rvec (r j)) = (valZ d (fun j => cq (r j)) : ℂ)
  | [], _, _ => by simp [val, valZ]
  | b :: d, r, hr => by
    simp only [val, valZ]
    rw [b.val_rvec hr, val_rvec d hr]
    split_ifs with h
    · rw [h]; simp
    · push_cast; rfl

end FormProduct

end MathlibExt.Algebra.Lie.E8TensorSquare

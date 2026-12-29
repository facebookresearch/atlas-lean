/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Internal.Weights
public import MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Internal.Minors

/-!
# Norm identities over an infinite field

For a weight silent at the prime characteristic `p` with exponents below the finite field size
`p ^ k`, the translated norm identities persist over an infinite extension (`extend_silent`).
Interpolation on the unitriangular group and a density argument allow arbitrary translating
matrices, even singular ones.
-/

@[expose] public section

open scoped MatrixGroups

namespace MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Jet

open Matrix Polynomial Flags

variable {n p : ℕ} {K F : Type} [Field K] [Field F]

private noncomputable def rev (n : ℕ) (K : Type) [Field K] :=
  Matrix.reindexRingEquiv K (Fin.revPerm (n := n))

private lemma rev_entry (A : Matrix (Fin n) (Fin n) K) (i j) :
    rev n K A i j = A i.rev j.rev := rfl

private lemma rev_rev (A : Matrix (Fin n) (Fin n) K) : rev n K (rev n K A) = A := by
  ext i j; rw [rev_entry,rev_entry, Fin.rev_rev, Fin.rev_rev]

private lemma front_rev (A : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    front i (rev n K A) = tailDet i.rev A := by
  let e : Set.Iic i ≃ Set.Ici i.rev := {
    toFun j := ⟨j.val.rev,Fin.rev_le_rev.mpr j.2⟩
    invFun j := ⟨j.val.rev,by
      have h := Fin.rev_le_rev.mpr (show i.rev ≤ j.val from j.property)
      simpa using h⟩
    left_inv := by intro j; ext; simp
    right_inv := by intro j; ext; simp }
  rw [front_eq, tailDet_eq]
  exact det_submatrix_equiv_self e (A.submatrix (fun j : Set.Ici i.rev => j.val)
    (fun j : Set.Ici i.rev => j.val))

private lemma weight_rev (e : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) K) (g : upper n K) :
    weight e (A * rev n K g.val) = ∏ i : Fin n, tailDet i.rev (rev n K A * g.val) ^ e i := by
  exact front_rev_product
  where
    front_rev_product : (∏ i : Fin n, front i (A * rev n K g.val) ^ e i) =
        ∏ i, tailDet i.rev (rev n K A * g.val) ^ e i := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← front_rev, _root_.map_mul, rev_rev]

private lemma small_weight {q : ℕ} {e : Fin n → ℕ} (he : ∀ i, e i < q)
    (A : Matrix (Fin n) (Fin n) K) :
    Small q (fun g : upper n K => weight e (A * rev n K g.val)) := by
  classical
  intro g r hr
  obtain ⟨b,hb⟩ := tail_step (rev n K A * g.val) r hr
  let y := r.1.2.rev
  let T := C (tailDet r.1.2 (rev n K A * g.val)) + X * C b
  let c := ∏ i ∈ Finset.univ.erase y, tailDet i.rev (rev n K A * g.val) ^ e i
  have hT : T.natDegree ≤ 1 := (natDegree_add_le _ _).trans
    (max_le (by simp) (natDegree_mul_le.trans (by simp)))
  refine ⟨T ^ e y * C c, ?_, ?_⟩
  · apply natDegree_mul_le.trans_lt
    rw [natDegree_C,add_zero,natDegree_pow]
    exact (Nat.mul_le_mul_left _ hT).trans_lt (by simpa using he y)
  intro t
  change _ = weight e (A * rev n K (g * elt r t).val)
  rw [weight_rev, ← Finset.mul_prod_erase _ _ (Finset.mem_univ y), Submonoid.coe_mul,
    ← mul_assoc, eval_mul, eval_pow, eval_C]
  congr 1
  · simp only [T, eval_add, eval_mul, eval_C, eval_X, y, Fin.rev_rev, hb, ite_true]
  unfold c
  apply Finset.prod_congr rfl
  intro i hi
  have h : i.rev ≠ r.1.2 := fun h => (Finset.mem_erase.mp hi).1 (by
    unfold y; rw [← h,Fin.rev_rev])
  rw [hb,ite_eq_right h,mul_zero,add_zero]

private lemma regular_weight (e : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) K) :
    Regular (fun g : upper n K => weight e (A * rev n K g.val)) := by
  let f (i : Fin n) (g : upper n K) := tailDet i.rev (rev n K A * g.val)
  have he : (fun g : upper n K => weight e (A * rev n K g.val)) = ∏ i, (f i)^e i := by
    funext g; simp only [weight_rev, Finset.prod_apply, Pi.pow_apply, f]
  rw [he]
  exact Regular.prod _ _ fun i _ => (regular_tail _ _).pow _

private lemma Small.sum {α : Type} {q : ℕ} (hq : 0 < q) (s : Finset α) (f : α → upper n K → K)
    (hf : ∀ i ∈ s, Small q (f i)) : Small q (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro g i _; exact ⟨0, by simpa using hq, by simp⟩
  | insert a s ha ih =>
    intro g i hi
    obtain ⟨P,hP,hp⟩ := hf a (by simp) g i hi
    obtain ⟨Q,hQ,hq⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)) g i hi
    exact ⟨P+Q,(natDegree_add_le _ _).trans_lt (max_lt hP hQ),by
      intro t; rw [eval_add,hp,hq,Finset.sum_insert ha,Pi.add_apply]⟩

private lemma upper_rev {A : Matrix (Fin n) (Fin n) K} (h : Upper A.transpose) :
    Upper (rev n K A) := by
  intro i j hij
  have he := h j.rev i.rev (Fin.rev_le_rev.mpr hij)
  change A i.rev j.rev = _ at he
  rw [rev_entry,he]; simp [eq_comm]

private lemma front_ext {k : Fin n} (φ : F →+* K) (A : Matrix (Fin n) (Fin n) F) :
    front k (φ.mapMatrix A) = φ (front k A) := by
  rw [front_eq, front_eq, RingHom.map_det]; rfl

/-- Extending the field commutes with evaluating a minor monomial. -/
lemma weight_ext (e : Fin n → ℕ) (φ : F →+* K) (A : Matrix (Fin n) (Fin n) F) :
    weight e (φ.mapMatrix A) = φ (weight e A) := by
  simp only [weight,front_ext,_root_.map_prod,_root_.map_pow]

/-- Transposition fixes each minor monomial. -/
lemma weight_transpose (e : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) K) :
    weight e A.transpose = weight e A := by simp only [weight, front_transpose]

/-- A minor monomial factors over an upper triangular right factor. -/
lemma weight_upper (e : Fin n → ℕ) (A B : Matrix (Fin n) (Fin n) K) (h : B.IsUpperTriangular) :
    weight e (A * B) = weight e A * weight e B := by
  rw [weight,weight,weight,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [front_mul (k := i) (h := B) (fun r s hr hs => h (hs.trans_lt hr)), mul_pow]

/-- Evaluating the entries of a polynomial matrix commutes with taking a minor monomial. -/
lemma weight_map {e : Fin n → ℕ} (g : Matrix (Fin n) (Fin n) K[X])
    (t : K) : (weight e ((evalRingHom t).mapMatrix g)) =
    (∏ i, ((g.submatrix (fun j : Set.Iic i => j.val) (fun j :
      Set.Iic i => j.val)).det) ^ e i).eval t := by
  change _ = (evalRingHom t) _
  rw [_root_.map_prod,weight]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [front_eq, _root_.map_pow, RingHom.map_det]; rfl

variable {α : Type} {s : Finset α}

private lemma weight_line [Infinite K] (e : Fin n → ℕ) (A : α → Matrix (Fin n) (Fin n) K)
    (B C' : Matrix (Fin n) (Fin n) K)
    (h : ∀ t : K, t ≠ 0 → ∑ i ∈ s, weight e (A i * (B + t • C')) = 0) :
    ∑ i ∈ s, weight e (A i * B) = 0 := by
  let g (i : α) : Matrix (Fin n) (Fin n) K[X] := (C (R := K)).mapMatrix (A i) *
    ((C (R := K)).mapMatrix B + (X : K[X]) • (C (R := K)).mapMatrix C')
  let G := ∑ i ∈ s, ∏ k, ((g i).submatrix (fun j : Set.Iic k => j.val)
    (fun j : Set.Iic k => j.val)).det ^ e k
  have hg (i : α) (t : K) : (evalRingHom t).mapMatrix (g i) = A i * (B + t • C') := by
    have hc (M : Matrix (Fin n) (Fin n) K) : (evalRingHom t).mapMatrix (C.mapMatrix M) = M := by
      ext a b; exact eval_C
    unfold g
    rw [_root_.map_mul, _root_.map_add, hc, hc]
    congr 2
    ext a b
    change eval t (X * C (C' a b)) = t * C' a b
    rw [eval_mul,eval_X,eval_C]
  have hG (t : K) : G.eval t = ∑ i ∈ s, weight e (A i * (B + t • C')) := by
    unfold G
    rw [eval_finsetSum]
    exact Finset.sum_congr rfl fun i _ => by rw [← weight_map,hg]
  have h0 : G = 0 := by
    apply eq_of_infinite_eval_eq
    apply (Set.infinite_univ.sdiff (Set.finite_singleton (0 : K))).mono
    intro t ht; change G.eval t = eval t 0
    rw [hG,h t ht.2,eval_zero]
  simpa [h0] using (hG 0).symm

private def Done (d : ℕ) (A : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ j : Fin n, j.val < d → ∀ i, j < i → A i j = 0

private lemma clear (A : Matrix (Fin n) (Fin n) K) (j : Fin n) (h : Done j.val A)
    (ha : A j j ≠ 0) : ∃ L B, Upper (F := K) (n := n) L.transpose ∧
      Done (j.val + 1) B ∧ A = L * B := by
  let c (i : Fin n) := if j < i then A i j / A j j else 0
  let M := Matrix.of (fun i b : Fin n => if b = j then c i else 0)
  have hc : c j = 0 := by simp [c]
  have hm (V : Matrix (Fin n) (Fin n) K) (i l : Fin n) : (M * V) i l = c i * V j l := by
    simp [M, Matrix.mul_apply,ite_mul]
  have hz : M * M = 0 := by
    ext i l; rw [hm]; simp [M,hc]
  refine ⟨1+M,(1-M)*A,?_,?_,?_⟩
  · intro i l hli
    rw [Matrix.transpose_apply, Matrix.add_apply, Matrix.one_apply]
    have h₀ : M l i = 0 := by
      by_cases hv : i = j
      · subst i; simp [M,c,not_lt.mpr hli]
      simp [M,hv]
    rw [h₀,add_zero]; simp [eq_comm]
  · intro k hk i hi
    rw [sub_mul,one_mul,Matrix.sub_apply,hm]
    rcases (show k ≤ j by omega).eq_or_lt with hkj | hkj
    · subst k
      rw [show c i = _ from ite_eq_left hi, div_mul_cancel₀ _ ha,sub_self]
    rw [h k hkj _ hi,h k hkj _ hkj,mul_zero,sub_zero]
  rw [← mul_assoc, add_mul, one_mul, mul_sub, mul_one, hz, sub_zero, sub_add_cancel, one_mul]

private lemma dense [Infinite K] (e : Fin n → ℕ) (A : α → Matrix (Fin n) (Fin n) K)
    (h : ∀ L : Matrix (Fin n) (Fin n) K, Upper L.transpose → ∑ i ∈ s, weight e (A i * L) = 0)
    (B : Matrix (Fin n) (Fin n) K) : ∑ i ∈ s, weight e (A i * B) = 0 := by
  suffices ∀ t : ℕ, ∀ L : Matrix (Fin n) (Fin n) K, Upper L.transpose →
      ∀ C : Matrix (Fin n) (Fin n) K, Done (n-t) C →
        ∑ i ∈ s, weight e (A i * (L*C)) = 0 by
    simpa using this n 1 (by rw [transpose_one]; exact upper_one) B (by intro j hj; omega)
  intro t
  induction t with
  | zero =>
    intro L hL C hC
    have hu : C.IsUpperTriangular := fun i j h => hC j j.isLt i h
    simp only [← mul_assoc,weight_upper e _ _ hu,← Finset.sum_mul,h L hL,zero_mul]
  | succ t ih =>
    intro L hL C hC
    by_cases hnt : n ≤ t
    · exact ih L hL C (by intro k hk; omega)
    let j : Fin n := ⟨n-(t+1),by omega⟩
    have hj : j.val+1 = n-t := by change n-(t+1)+1=n-t; omega
    have hstep (M : Matrix (Fin n) (Fin n) K) (hm : Done j.val M) (hv : M j j ≠ 0) :
        ∑ i ∈ s, weight e (A i * (L*M)) = 0 := by
      obtain ⟨R,T,hR,hT,he⟩ := clear M j hm hv
      rw [hj] at hT
      simp only [he, ← mul_assoc L]
      exact ih (L*R) (by rw [transpose_mul]; exact upper_mul hR hL) T hT
    by_cases hc : C j j = 0
    · apply weight_line e A (L*C) (L * Matrix.single j j 1)
      intro x hx
      have hD : Done j.val (C + x • Matrix.single j j 1) := by
        intro k hk i hi
        have hne : j ≠ k := (show k < j from hk).ne'
        simp [hC k hk i hi,hne]
      have hne : (C + x • Matrix.single j j (1:K) : Matrix (Fin n)
        (Fin n) K) j j ≠ 0 := by simp [hc,hx]
      simpa only [mul_add,mul_smul_comm] using hstep _ hD hne
    exact hstep C hC hc

variable [Infinite K] [Finite F] [Fact p.Prime] [CharP K p] {k : ℕ}

private theorem extend_right (hq : Nat.card F = p ^ k) (φ : F →+* K) {e : Fin n → ℕ}
    (he : ∀ i, e i < Nat.card F) (A : α → Matrix (Fin n) (Fin n) K)
    (hz : ∀ v : SL(n, F), ∑ i ∈ s, weight e (A i * φ.mapMatrix v.val) = 0)
    (B : Matrix (Fin n) (Fin n) K) : ∑ i ∈ s, weight e (A i * B) = 0 := by
  let f (i : α) (g : upper n K) := weight e (A i * rev n K g.val)
  have hr : Regular (∑ i ∈ s, f i) := Regular.sum s f (fun i _ => regular_weight e (A i))
  have hs : Small (Nat.card F) (∑ i ∈ s, f i) :=
    Small.sum Nat.card_pos s f (fun i _ => small_weight he (A i))
  have h : (∑ i ∈ s, f i) = 0 := by
    apply interpolate hq φ _ hr hs
    intro u
    let v : SL(n, F) := ⟨rev n F u.val.val,
      (Matrix.det_reindex_self Fin.revPerm u.val.val).trans u.val.2⟩
    have hv : rev n K (cast n φ u).val = φ.mapMatrix v.val := rfl
    simpa only [Finset.sum_apply, f, hv] using hz v
  apply dense e A _ B
  intro L hL
  have hv := congrFun h (⟨rev n K L,upper_rev hL⟩ : upper n K)
  simpa only [Finset.sum_apply,f,rev_rev,Pi.zero_apply] using hv

/-- For a silent weight at the characteristic with exponents below the finite field size, the sum
over the projective period of each element tested by `Missing` vanishes on all translates over an
infinite extension. -/
theorem extend_silent (hq : Nat.card F = p ^ k) (φ : F →+* K) {e : Fin n → ℕ}
    (he : ∀ i, e i < Nat.card F) (hs : Silent p F e) (x : SL(n, F))
    (hm : Missing p (QuotientGroup.mk' (Subgroup.center SL(n, F)) x)) (A B :
      Matrix (Fin n) (Fin n) K) :
    (∑ i ∈ Finset.range (orderOf (QuotientGroup.mk' (Subgroup.center SL(n, F)) x)),
      weight e (A * (φ.mapMatrix x.val) ^ i * B)) = 0 := by
  let S := Finset.range (orderOf (QuotientGroup.mk' (Subgroup.center SL(n, F)) x))
  let Y (i : ℕ) := (φ.mapMatrix x.val)^i
  have hv (u : SL(n, F)) : ∑ i ∈ S, weight e (φ.mapMatrix u.val * Y i * B) = 0 := by
    apply extend_right hq φ he (fun i => φ.mapMatrix u.val * Y i) _ B
    intro v
    have h := congrArg φ (hs x hm u v)
    rw [_root_.map_sum,_root_.map_zero] at h
    simp only [← weight_ext, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_pow,
      _root_.map_mul, _root_.map_pow] at h
    exact h
  have hu : ∑ i ∈ S, weight e ((Y i * B).transpose * A.transpose) = 0 := by
    apply extend_right hq φ he (fun i => (Y i * B).transpose) _ A.transpose
    intro u
    have h := hv (Matrix.SpecialLinearGroup.transpose u)
    have ht : φ.mapMatrix (Matrix.SpecialLinearGroup.transpose u).val =
      (φ.mapMatrix u.val).transpose := rfl
    rw [show (fun i => weight e ((Y i * B).transpose * φ.mapMatrix u.val)) =
      (fun i => weight e (φ.mapMatrix (Matrix.SpecialLinearGroup.transpose u).val *
        Y i * B)) from by
        funext i; rw [ht, mul_assoc, ← weight_transpose _ ((Y i * B).transpose * φ.mapMatrix u.val),
          transpose_mul,transpose_transpose]]
    exact h
  simpa only [← transpose_mul,weight_transpose, mul_assoc,Y,S] using hu

end MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Jet

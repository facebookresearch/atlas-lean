/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.GroupTheory.MetabelianConjugacy.UnitSeparation
public import MathlibExt.GroupTheory.MetabelianConjugacy.UnitIndependenceFaithful
public import MathlibExt.GroupTheory.MetabelianConjugacy.CertCode

/-!
# A check for the independence of units in finitely presented rings

For a duplicate-free list of indices, a coded family of units in a finitely presented
commutative ring is multiplicatively independent on that list if the units and inverses
are integral over `ℤ` and the certificate passes `Chk` (`chk_sound`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.MetabelianConjugacy.Internal

noncomputable section

open FreeAbelianGroup (of)

variable {A M G I J : Type} [CommGroup A] [AddCommGroup M] [Group G]

namespace OrbitReduction

open PolynomialSearch

variable {B : Type} [AddCommGroup B] [Module (Pol I) B]

variable {s t : List I} {x y z : B}

variable (K : Submodule (Pol I) (Row I J))

namespace ExtraVariable

variable {D : Type} [AddCommGroup D] [Module (Pol (Option I)) D]

variable {D' : Type} [AddCommGroup D'] [Module (Pol I) D']

namespace Eliminate

variable {R E H : Type} [CommRing R] [AddCommGroup E] [Module R E]
  [AddCommGroup H] [Module R H]

variable (T : Module.End R E) (U : Submodule R E)

variable [DecidableEq I]

section Ann

variable {V D : Type} [AddCommGroup V] [Module (Pol I) V]

namespace Separation
open Rank

variable {D : Type} [CommRing D]

variable [Finite I] [Primcodable I]

variable {Z : Type} [Primcodable Z]

open MathlibExt.GroupTheory.MetabelianConjugacy.Internal.RatCode
open MathlibExt.GroupTheory.MetabelianConjugacy.Internal.UnitIndependence

/-- The matrix code assigned to a variable. -/
def lookupM (X : List (I × Mc)) (i : I) : Mc := (X.lookup i).getD []

/-- The matrix code of a monomial. -/
def evWord (D : ℕ) (X : List (I × Mc)) (w : List I) : Mc :=
  w.foldr (fun i P => mmul D (lookupM X i) P) (mone D)

/-- The matrix code of a polynomial code. -/
def evCode (D : ℕ) (X : List (I × Mc)) (c : Scalar I) : Mc :=
  c.foldr (fun t P => madd D (cond t.2.2 (evWord D X t.1) (mneg D (evWord D X t.1))) P) (mzero D)

/-- The polynomial of a code with a leading signed monomial. -/
theorem scalar_cons (w : List I) (b : Bool) (l : Scalar I) :
    scalar ((w, (), b) :: l) = cond b (mono w) (-mono w) + scalar l := by
  simp [scalar, row_cons]

/-- The polynomial of the empty code is zero. -/
theorem scalar_nil : scalar ([] : Scalar I) = 0 := by simp [scalar]

section Induced

variable (D : ℕ) (X : List (I × Mc))

/-- The matrix code of a monomial has the product of the assigned matrices as its value. -/
theorem mval_evWord (w : List I) :
    mval D (evWord D X w) = (w.map fun i => mval D (lookupM X i)).prod := by
  induction w with
  | nil => simp [evWord, mval_mone]
  | cons i w ih => simp only [evWord, List.foldr_cons] at ih ⊢; rw [mval_mmul, ih]; simp

/-- The matrix code of a polynomial code with a leading signed monomial. -/
theorem mval_evCode_cons (w : List I) (b : Bool) (l : Scalar I) :
    mval D (evCode D X ((w, (), b) :: l)) =
      cond b (mval D (evWord D X w)) (-mval D (evWord D X w)) + mval D (evCode D X l) := by
  simp only [evCode, List.foldr_cons]
  rw [mval_madd]
  cases b <;> simp [mval_mneg]

/-- The matrix code of the empty polynomial code is the zero matrix. -/
theorem mval_evCode_nil : mval D (evCode D X []) = 0 := by simp [evCode, mval_mzero]

/-- Assigned matrices that commute give a ring hom from polynomials matching the code
evaluation. -/
private theorem exists_evalHom (hc : ∀ i j, Commute (mval D (lookupM X i)) (mval D (lookupM X j))) :
    ∃ φ : Pol I →+* Matrix (Fin D) (Fin D) ℚ,
      ∀ c : Scalar I, φ (scalar c) = mval D (evCode D X c) := by
  classical
  set R0 := Subring.closure (Set.range fun i => mval D (lookupM X i)) with hR0
  have hcomm : IsMulCommutative R0 := Subring.isMulCommutative_closure (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    exact hc i j)
  letI : CommRing R0 := { (inferInstance : Ring R0) with mul_comm := isMulCommutative_iff.mp hcomm }
  let g : I → R0 := fun i => ⟨mval D (lookupM X i), Subring.subset_closure ⟨i, rfl⟩⟩
  let φ0 : Pol I →+* R0 := MvPolynomial.eval₂Hom (Int.castRingHom R0) g
  refine ⟨(Subring.subtype R0).comp φ0, fun c => ?_⟩
  have hmono : ∀ w : List I, ((Subring.subtype R0).comp φ0) (mono w) =
      mval D (evWord D X w) := by
    intro w
    rw [mval_evWord]
    induction w with
    | nil => simp [mono]
    | cons i w ih =>
      simp only [mono, List.map_cons, List.prod_cons, map_mul] at ih ⊢
      rw [ih]
      simp [φ0, g]
  induction c with
  | nil => rw [scalar_nil, map_zero, mval_evCode_nil]
  | cons t l ih =>
    obtain ⟨w, u, b⟩ := t
    cases u
    rw [scalar_cons, mval_evCode_cons, map_add, ih]
    cases b
    · simp only [cond_false]; rw [map_neg, hmono]
    · simp only [cond_true]; rw [hmono]

private theorem exists_algHom {L : List (Scalar I)}
    (hc : ∀ i j, Commute (mval D (lookupM X i)) (mval D (lookupM X j)))
    (hrel : ∀ g ∈ L, mval D (evCode D X g) = 0) :
    ∃ ρ : AlgebraQ L →+* Matrix (Fin D) (Fin D) ℚ,
      ∀ c, ρ (valueOf L c) = mval D (evCode D X c) := by
  obtain ⟨φ, hφ⟩ := exists_evalHom D X hc
  have hker : ∀ a ∈ ideal L, φ a = 0 := by
    intro a ha
    have hle : ideal L ≤ RingHom.ker φ := by
      rw [ideal, Ideal.span_le]
      rintro _ ⟨g, hg, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, hφ]
      exact hrel g hg
    exact hle ha
  exact ⟨Ideal.Quotient.lift (ideal L) φ hker, fun c => by
    rw [valueOf, Ideal.Quotient.lift_mk, hφ]⟩

end Induced

section Bridge

variable {C : Type} [CommMonoid C]

private theorem ev_eq_prod_count (s : List I) (hs : s.Nodup) (f : I → C) (l : List I)
    (hl : Rank.inside s l) :
    Rank.ev f l = ∏ k : Fin s.length, f (s.get k) ^ l.count (s.get k) := by
  classical
  induction l with
  | nil => simp [Rank.ev]
  | cons x l ih =>
    have hx : x ∈ s := hl x List.mem_cons_self
    have ih' := ih fun i hi => hl i (List.mem_cons_of_mem _ hi)
    obtain ⟨k0, hk0⟩ := List.mem_iff_get.mp hx
    have hrw : Rank.ev f (x :: l) = f x * Rank.ev f l := by simp [Rank.ev]
    rw [hrw, ih']
    simp only [List.count_cons, pow_add, Finset.prod_mul_distrib]
    rw [mul_comm]
    congr 1
    have hk0' : s[(k0 : ℕ)] = x := hk0
    rw [Finset.prod_eq_single k0]
    · simp [hk0']
    · intro k _ hk
      have : x ≠ s[(k : ℕ)] := by
        intro h
        apply hk
        exact (List.Nodup.get_inj_iff hs).mp (h.symm.trans hk0.symm)
      simp [this]
    · simp

private theorem count_rep (s : List I) (hs : s.Nodup) (c : Fin s.length → ℕ) (k : Fin s.length) :
    ((List.finRange s.length).flatMap fun k => List.replicate (c k) (s.get k)).count (s.get k) =
      c k := by
  classical
  rw [List.count_flatMap]
  have : (List.map (List.count (s.get k) ∘ fun k => List.replicate (c k) (s.get k))
      (List.finRange s.length)) = (List.finRange s.length).map
        (fun k' => if k' = k then c k' else 0) := by
    refine List.map_congr_left fun k' _ => ?_
    simp only [Function.comp_apply, List.count_replicate]
    by_cases h : k' = k
    · subst h; simp
    · have : s[(k' : ℕ)] ≠ s[(k : ℕ)] := fun h' => h ((List.Nodup.get_inj_iff hs).mp h')
      simp [this, h]
  rw [this, ← List.sum_toFinset _ (List.nodup_finRange _)]
  simp [Finset.sum_ite_eq']

private theorem inside_rep (s : List I) (c : Fin s.length → ℕ) :
    Rank.inside s ((List.finRange s.length).flatMap fun k => List.replicate (c k) (s.get k)) := by
  intro i hi
  obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp hi
  rw [(List.mem_replicate.mp hk).2]
  exact List.get_mem s k

/-- For a duplicate-free list `s`, if `u` lists units matching the values of `f` along `s`,
`Rank.distinct s f` is equivalent to multiplicative independence of `u`. -/
theorem distinct_iff {B : Type} [CommRing B] (s : List I) (hs : s.Nodup) (f : I → B)
    (u : Fin s.length → Bˣ) (hu : ∀ k, (u k : B) = f (s.get k)) :
    Rank.distinct s f ↔ ∀ e : Fin s.length → ℤ, wp u e = 1 → e = 0 := by
  classical
  have hnat : ∀ a : Fin s.length → ℕ,
      (((∏ k, u k ^ (a k : ℤ)) : Bˣ) : B) = ∏ k, f (s.get k) ^ a k := by
    intro a
    rw [Units.coe_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [zpow_natCast, Units.val_pow_eq_pow_val, hu]
  have hsplit : ∀ (e : Fin s.length → ℤ) (a b : Fin s.length → ℕ),
      (∀ k, e k = a k - b k) → wp u e = (∏ k, u k ^ (a k : ℤ)) * (∏ k, u k ^ (b k : ℤ))⁻¹ := by
    intro e a b hab
    rw [wp, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [hab k, zpow_sub]
  constructor
  · intro hd e he
    set a : Fin s.length → ℕ := fun k => (e k).toNat with ha
    set b : Fin s.length → ℕ := fun k => (-e k).toNat with hb
    have hab : ∀ k, e k = a k - b k := fun k => by simp [ha, hb]
    have hU := ev_eq_prod_count s hs f _ (inside_rep s a)
    have hV := ev_eq_prod_count s hs f _ (inside_rep s b)
    simp only [count_rep s hs] at hU hV
    have hev : Rank.ev f ((List.finRange s.length).flatMap fun k => List.replicate (a k)
        (s.get k)) =
        Rank.ev f ((List.finRange s.length).flatMap fun k => List.replicate (b k) (s.get k)) := by
      rw [hU, hV, ← hnat a, ← hnat b]
      have h1 := hsplit e a b hab
      rw [he] at h1
      have h2 := congrArg (fun w : Bˣ => w * ∏ k, u k ^ (b k : ℤ)) h1
      simp only [one_mul, inv_mul_cancel_right] at h2
      rw [h2]
    have h3 := hd _ _ (inside_rep s a) (inside_rep s b) hev
    funext k
    have h4 := h3 (s.get k)
    rw [count_rep s hs, count_rep s hs] at h4
    rw [hab k, h4, sub_self]
    rfl
  · intro h l m hl hm hev i
    set e : Fin s.length → ℤ := fun k => (l.count (s.get k) : ℤ) - m.count (s.get k) with he
    have h1 := hsplit e (fun k => l.count (s.get k)) (fun k => m.count (s.get k)) (fun k => rfl)
    have h2 : wp u e = 1 := by
      rw [h1, mul_inv_eq_one]
      apply Units.ext
      rw [hnat, hnat, ← ev_eq_prod_count s hs f l hl, ← ev_eq_prod_count s hs f m hm, hev]
    have h3 := h e h2
    by_cases hi : i ∈ s
    · obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hi
      have := congrFun h3 k
      simp only [he, Pi.zero_apply, sub_eq_zero] at this
      exact_mod_cast this
    · rw [List.count_eq_zero_of_not_mem (fun h' => hi (hl i h')),
        List.count_eq_zero_of_not_mem (fun h' => hi (hm i h'))]

end Bridge



section MatE

private theorem ofFn_eq_map_range {M : Type*} {n : ℕ} (f : Fin n → M) (g : ℕ → M)
    (h : ∀ k : Fin n, f k = g k) : List.ofFn f = (List.range n).map g := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  exact h ⟨i, by simpa using h1⟩

/-- For a ring map `ρ` to rational matrices, if `Ws` has length `n` and `Ws, Winv` code
all `n` images of the units and their inverses, `matE` codes the image of their product
of powers, with missing exponents read as zero. -/
theorem matE_eq {B : Type*} [CommRing B] {n D : ℕ} (ρ : B →+* Matrix (Fin D) (Fin D) ℚ)
    (u : Fin n → Bˣ) (Ws Winv : List Mc) (hlen : Ws.length = n)
    (hW : ∀ k : Fin n, mval D (Ws.getD k []) = ρ (u k) ∧
      mval D (Winv.getD k []) = ρ ((u k)⁻¹ : Bˣ)) (e : List Zc) :
    mat ρ u (fun k => zval (e.getD k (0, 0))) = mval D (matE D Ws Winv e) := by
  classical
  let U : ℕ → (Matrix (Fin D) (Fin D) ℚ)ˣ := fun k =>
    if h : k < n then Units.map ρ.toMonoidHom (u ⟨k, h⟩) else 1
  have hU : ∀ k < Ws.length, mval D (Ws.getD k []) = U k ∧
      mval D (Winv.getD k []) = ((U k)⁻¹ : (Matrix (Fin D) (Fin D) ℚ)ˣ) := by
    intro k hk
    rw [hlen] at hk
    have := hW ⟨k, hk⟩
    simp only [U, dif_pos hk]
    exact ⟨this.1, by rw [this.2]; rfl⟩
  rw [mval_matE D Ws Winv e U hU, hlen, mat, wp, Units.coe_prod, ← Fin.prod_ofFn, map_list_prod,
    List.map_ofFn]
  congr 1
  apply ofFn_eq_map_range
  intro k
  simp only [Function.comp_apply, U, dif_pos k.2, Fin.eta]
  rw [← map_zpow, Units.coe_map]
  rfl

end MatE

/-- The data of a certificate. -/
abbrev CC (I : Type) := (ℕ × List (I × Mc)) × (List Mc × List (List Zc) × List Mc × List Mc × ℕ) ×
  (List (List Zc) × List (List Qc × List Qc) × List Qc × ℕ)

/-- The matrix codes of the members. -/
def wsOf (s : List I) (p : Family I) (cc : CC I) : List Mc :=
  s.map fun i => evCode cc.1.1 cc.1.2 (codeAt p.2 i)

/-- An entry of an integer vector code at a given row and column of a list of vectors. -/
def zat (zs : List (List Zc)) (j k : ℕ) : ℤ := zval ((zs.getD j []).getD k (0, 0))

/-- A boundary entry of a net point: its absolute value is `T`. -/
def bnd (T : ℕ) (x : Zc) : Prop := x.1 = x.2 + T ∨ x.2 = x.1 + T

/-- The net condition at one point and exponent. -/
def netc (D : ℕ) (P : Qc) (M : Mc) (m : ℕ) : Prop :=
  qlt (qmul (qpowc P m) ((D * D, 0), 0)) (qmul (mtrace D (mpow D M m)) (mtrace D (mpow D M m)))

/-- The check of a certificate. -/
def Chk (s : List I) (p : Family I) (cc : CC I) : Prop :=
  let D := cc.1.1
  let X := cc.1.2
  let Winv := cc.2.1.1
  let zs := cc.2.1.2.1
  let Ls := cc.2.1.2.2.1
  let φs := cc.2.1.2.2.2.1
  let N := cc.2.1.2.2.2.2
  let ys := cc.2.2.1
  let co := cc.2.2.2.1
  let Rs := cc.2.2.2.2.1
  let T := cc.2.2.2.2.2
  let Ws := wsOf s p cc
  let n := s.length
  (∀ a ∈ X, ∀ b ∈ X, meq D (mmul D a.2 b.2) (mmul D b.2 a.2)) ∧
  (∀ g ∈ p.1, meq D (evCode D X g) (mzero D)) ∧
  (∀ k ∈ List.range n, meq D (mmul D (Ws.getD k []) (Winv.getD k [])) (mone D)) ∧
  (∀ j ∈ List.range zs.length, meq D (mpow D (Ls.getD j []) N) (mzero D)) ∧
  (∀ j ∈ List.range zs.length, meq D (expM D N (Ls.getD j [])) (matE D Ws Winv (zs.getD j []))) ∧
  (∀ j ∈ List.range zs.length, ∀ j' ∈ List.range zs.length,
    meq D (mmul D (Ls.getD j []) (Ls.getD j' [])) (mmul D (Ls.getD j' []) (Ls.getD j []))) ∧
  (∀ a ∈ List.range zs.length, ∀ b ∈ List.range zs.length,
    qeq (pairM D (φs.getD a []) (Ls.getD b [])) (if a = b then qone else qzero)) ∧
  (∀ k ∈ List.range n, ∀ t ∈ List.range n,
    qeq (qadd (qsum ((List.range zs.length).map fun j =>
        qmul ((co.getD k ([], [])).1.getD j qzero) (qofZ ((zs.getD j []).getD t (0, 0)))))
      (qsum ((List.range ys.length).map fun l =>
        qmul ((co.getD k ([], [])).2.getD l qzero) (qofZ ((ys.getD l []).getD t (0, 0))))))
      (if t = k then qone else qzero)) ∧
  (∀ l ∈ List.range ys.length, qle (mentry D (matE D Ws Winv (ys.getD l []))) (Rs.getD l qzero) ∧
    qle (mentry D (matE D Ws Winv (negV (ys.getD l [])))) (Rs.getD l qzero)) ∧
  0 < T ∧
  (∀ c ∈ box T ys.length, (∀ l ∈ List.range ys.length, ¬ bnd T (c.getD l (0, 0))) ∨
    ∃ m, netc D (qprod ((List.range ys.length).map fun l => Rs.getD l qzero))
        (matE D Ws Winv (combo n ys c)) m ∨
      netc D (qprod ((List.range ys.length).map fun l => Rs.getD l qzero))
        (matE D Ws Winv (negV (combo n ys c))) m)

private theorem mem_of_lookup {X : List (I × Mc)} {i : I} {m : Mc} (h : X.lookup i = some m) :
    (i, m) ∈ X := by
  induction X with
  | nil => simp at h
  | cons a X ih =>
    obtain ⟨k, v⟩ := a
    by_cases hk : i = k
    · subst hk
      simp only [List.lookup, beq_self_eq_true] at h
      cases h
      exact List.mem_cons_self
    · have : (i == k) = false := by simpa using hk
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem mval_nil (D : ℕ) : mval D [] = 0 := by
  funext i j; simp [mval, ent]

private theorem commute_lookupM {D : ℕ} {X : List (I × Mc)}
    (h : ∀ a ∈ X, ∀ b ∈ X, meq D (mmul D a.2 b.2) (mmul D b.2 a.2)) (i j : I) :
    Commute (mval D (lookupM X i)) (mval D (lookupM X j)) := by
  have key : ∀ i, lookupM X i = [] ∨ ∃ a ∈ X, lookupM X i = a.2 := by
    intro i
    unfold lookupM
    cases hx : X.lookup i with
    | none => left; rfl
    | some m => right; exact ⟨(i, m), mem_of_lookup hx, rfl⟩
  rcases key i with hi | ⟨a, ha, hi⟩
  · rw [hi, mval_nil]; exact Commute.zero_left _
  rcases key j with hj | ⟨b, hb, hj⟩
  · rw [hj, mval_nil]; exact Commute.zero_right _
  rw [hi, hj]
  have := (meq_iff _ _ _).mp (h a ha b hb)
  rw [mval_mmul, mval_mmul] at this
  exact this

/-- A list product of `q` codes, padding missing entries with `qzero`, has as value the
product of those `q` values indexed by `Fin q`. -/
theorem qval_qprod_range (Rs : List Qc) (q : ℕ) :
    qval (qprod ((List.range q).map fun l => Rs.getD l qzero)) =
      ∏ l : Fin q, qval (Rs.getD l qzero) := by
  rw [qval_qprod, List.map_map]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, Fin.prod_univ_castSucc]
    simp

/-- The code of a net point. -/
private def ncode (T : ℕ) {q : ℕ} (c : Fin q → ℤ) : List Zc :=
  (List.finRange q).map fun l => ((c l + T).toNat, T)

private theorem ncode_spec (T : ℕ) {q : ℕ} (c : Fin q → ℤ) (hc : ∀ l, |c l| ≤ T) :
    ncode T c ∈ box T q ∧ ∀ l : Fin q, zval ((ncode T c).getD l (0, 0)) = c l := by
  have hval : ∀ l : Fin q, zval ((ncode T c).getD l (0, 0)) = c l := by
    intro l
    rw [ncode, List.getD_eq_getElem _ _ (by simp)]
    simp only [List.getElem_map, List.getElem_finRange, zval, Fin.cast_mk, Fin.eta]
    have := (abs_le.mp (hc l)).1
    rw [Int.toNat_of_nonneg (by omega)]
    simp
  refine ⟨(mem_box T q _).mpr ⟨by simp [ncode], ?_⟩, hval⟩
  intro x hx
  simp only [ncode, List.mem_map, List.mem_finRange, true_and] at hx
  obtain ⟨l, rfl⟩ := hx
  refine ⟨rfl, ?_⟩
  have := abs_le.mp (hc l)
  omega

/-- A member of a family is the value of its assigned polynomial code. -/
theorem member_eq (p : Family I) (i : I) : member p i = valueOf p.1 (codeAt p.2 i) := rfl

/-- For a duplicate-free list, if the members are integral units with integral inverses
and `Chk` holds for the supplied data, they are units with distinct products of powers. -/
theorem chk_sound (s : List I) (hs : s.Nodup) (p : Family I) (cc : CC I) (hint : integral s p)
    (hc : Chk s p cc) : good s p := by
  classical
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := hc
  set D := cc.1.1 with hD
  set X := cc.1.2 with hX
  set Winv := cc.2.1.1 with hWinv
  set zs := cc.2.1.2.1 with hzs
  set Ls := cc.2.1.2.2.1 with hLs
  set φs := cc.2.1.2.2.2.1 with hφs
  set N := cc.2.1.2.2.2.2 with hN
  set ys := cc.2.2.1 with hys
  set co := cc.2.2.2.1 with hco
  set Rs := cc.2.2.2.2.1 with hRs
  set T := cc.2.2.2.2.2 with hT
  set Ws := wsOf s p cc with hWs
  set n := s.length with hn
  have hU : ∀ i ∈ s, IsUnit (member p i) := fun i hi => by
    obtain ⟨-, b, hb, -⟩ := hint i hi
    exact IsUnit.of_mul_eq_one b hb
  refine ⟨hU, ?_⟩
  let u : Fin n → (AlgebraQ p.1)ˣ := fun k => (hU _ (List.get_mem s k)).unit
  rw [distinct_iff s hs (member p) u (fun k => (hU _ (List.get_mem s k)).unit_spec)]
  have hcomm := commute_lookupM c1
  have hrel : ∀ g ∈ p.1, mval D (evCode D X g) = 0 := fun g hg => by
    rw [(meq_iff _ _ _).mp (c2 g hg), mval_mzero]
  obtain ⟨ρ, hρ⟩ := exists_algHom D X hcomm hrel
  have hWk : ∀ k : Fin n, mval D (Ws.getD k []) = ρ (u k) ∧
      mval D (Winv.getD k []) = ρ ((u k)⁻¹ : (AlgebraQ p.1)ˣ) := by
    intro k
    have h1 : mval D (Ws.getD k []) = ρ (u k) := by
      rw [hWs, wsOf, List.getD_eq_getElem _ _ (by simpa [hn] using k.2)]
      simp only [List.getElem_map]
      rw [IsUnit.unit_spec, member_eq, hρ]
      rfl
    refine ⟨h1, ?_⟩
    have h2 := (meq_iff _ _ _).mp (c3 k (List.mem_range.mpr k.2))
    rw [mval_mmul, mval_mone, h1] at h2
    have h3 : ρ ((u k)⁻¹ : (AlgebraQ p.1)ˣ) * ρ (u k) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    calc mval D (Winv.getD k []) = (ρ ((u k)⁻¹ : (AlgebraQ p.1)ˣ) * ρ (u k)) *
          mval D (Winv.getD k []) := by rw [h3, one_mul]
      _ = ρ ((u k)⁻¹ : (AlgebraQ p.1)ˣ) := by rw [mul_assoc, h2, mul_one]
  have hlen : Ws.length = n := by simp [hWs, wsOf, hn]
  have hmat := matE_eq ρ u Ws Winv hlen hWk
  have hj : ∀ j : Fin zs.length, (j : ℕ) ∈ List.range zs.length := fun j => List.mem_range.mpr j.2
  have hLnil : ∀ j : Fin zs.length, mval D (Ls.getD j []) ^ N = 0 := fun j => by
    have := (meq_iff _ _ _).mp (c4 j (hj j))
    rwa [mval_mpow, mval_mzero] at this
  have hnet : ∀ (M : Mc) (m : ℕ), netc D (qprod
      ((List.range ys.length).map fun l => Rs.getD l qzero))
      M m → (∏ l : Fin ys.length, qval (Rs.getD l qzero)) ^ m * (D : ℚ) ^ 2 <
        (Matrix.trace (mval D M ^ m)) ^ 2 := by
    intro M m hm
    unfold netc at hm
    rw [qlt_iff, qval_qmul, qval_qmul, qval_qpowc, qval_qprod_range, qval_mtrace, mval_mpow] at hm
    have hDD : qval ((D * D, 0), 0) = (D : ℚ) ^ 2 := by simp [qval, zval]; ring
    rw [hDD] at hm
    rw [sq (Matrix.trace _)]
    exact hm
  let C : Cert (mat ρ u) :=
    { r := zs.length
      q := ys.length
      z := fun j k => zat zs j k
      L := fun j => mval D (Ls.getD j [])
      y := fun l k => zat ys l k
      R := fun l => qval (Rs.getD l qzero)
      T := T
      nil := fun j => ⟨N, hLnil j⟩
      comm := fun j j' => by
        have := (meq_iff _ _ _).mp (c6 j (hj j) j' (hj j'))
        rw [mval_mmul, mval_mmul] at this
        exact this
      exp := fun j => by
        rw [IsNilpotent.exp_eq_sum (hLnil j), ← mval_expM, (meq_iff _ _ _).mp (c5 j (hj j)),
          ← hmat]
        rfl
      indep := by
        refine Fintype.linearIndependent_iff.mpr fun g hg a => ?_
        have hpair : ∀ b : Fin zs.length, ∑ i : Fin D, ∑ j : Fin D,
            mval D (φs.getD a []) i j * mval D (Ls.getD b []) i j = if a = b then 1 else 0 := by
          intro b
          have := (qeq_iff _ _).mp (c7 a (hj a) b (hj b))
          rw [qval_pairM] at this
          rw [this]
          by_cases h : a = b
          · subst h; rw [if_pos rfl, if_pos rfl, qval_qone]
          · have h' : (a : ℕ) ≠ b := fun h' => h (Fin.ext h')
            rw [if_neg h', if_neg h, qval_qzero]
        have hz : ∑ i : Fin D, ∑ j : Fin D, mval D (φs.getD a []) i j *
            (∑ b : Fin zs.length, g b • mval D (Ls.getD b [])) i j = 0 := by
          rw [hg]; simp
        have hsw : ∑ i : Fin D, ∑ j : Fin D, mval D (φs.getD a []) i j *
            (∑ b : Fin zs.length, g b • mval D (Ls.getD b [])) i j =
            ∑ b : Fin zs.length, g b * ∑ i : Fin D, ∑ j : Fin D,
              mval D (φs.getD a []) i j * mval D (Ls.getD b []) i j := by
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
          calc _ = ∑ i : Fin D, ∑ b : Fin zs.length, ∑ j : Fin D,
                mval D (φs.getD a []) i j * (g b * mval D (Ls.getD b []) i j) :=
                Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ b : Fin zs.length, ∑ i : Fin D, ∑ j : Fin D,
                mval D (φs.getD a []) i j * (g b * mval D (Ls.getD b []) i j) := Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ =>
                Finset.sum_congr rfl fun j _ => by ring
        simp_rw [hpair] at hsw
        rw [hz] at hsw
        have : ∑ b : Fin zs.length, g b * (if a = b then (1 : ℚ) else 0) = g a := by
          simp
        rw [← this]
        exact hsw.symm
      span := by
        rw [eq_top_iff]
        have hstd : ∀ k : Fin n, (Pi.single k 1 : Fin n → ℚ) ∈ Submodule.span ℚ
            (Set.range (fun j : Fin zs.length => fun i : Fin n => ((zat zs j i : ℤ) : ℚ)) ∪
              Set.range (fun l : Fin ys.length => fun i : Fin n => ((zat ys l i : ℤ) : ℚ))) := by
          intro k
          set α := (co.getD k ([], [])).1
          set β := (co.getD k ([], [])).2
          have heq : (Pi.single k 1 : Fin n → ℚ) =
              ∑ j : Fin zs.length, qval (α.getD j qzero) •
                (fun t : Fin n => ((zat zs j t : ℤ) : ℚ)) +
              ∑ l : Fin ys.length, qval (β.getD l qzero) •
                (fun t : Fin n => ((zat ys l t : ℤ) : ℚ)) := by
            funext t
            have := (qeq_iff _ _).mp (c8 k (List.mem_range.mpr k.2) t (List.mem_range.mpr t.2))
            rw [qval_qadd, qval_qsum, qval_qsum, List.map_map, List.map_map, sum_range_fin,
              sum_range_fin] at this
            simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            rw [Pi.single_apply]
            have h' : (if (t : ℕ) = k then qone else qzero) = if t = k then qone else qzero := by
              by_cases h : t = k
              · simp [h]
              · have : (t : ℕ) ≠ k := fun h' => h (Fin.ext h')
                simp [h, this]
            rw [h', apply_ite qval, qval_qone, qval_qzero] at this
            rw [← this]
            simp only [Function.comp_apply, qval_qmul, qval_qofZ, zat]
            rfl
          rw [heq]
          refine Submodule.add_mem _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
            (Submodule.subset_span (Or.inl ⟨j, rfl⟩))) (Submodule.sum_mem _ fun l _ =>
              Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨l, rfl⟩)))
        intro v _
        rw [← Finset.univ_sum_single v]
        refine Submodule.sum_mem _ fun k _ => ?_
        rw [show Pi.single k (v k) = v k • (Pi.single k 1 : Fin n → ℚ) by
          funext t; by_cases h : t = k
          · subst h; simp
          · simp [Pi.single_apply, h]]
        exact Submodule.smul_mem _ _ (hstd k)
      bound := fun l => by
        have hl := List.mem_range.mpr l.2
        obtain ⟨b1, b2⟩ := c9 l hl
        rw [qle_iff, qval_mentry] at b1 b2
        refine ⟨?_, ?_⟩
        · have : mat ρ u (fun k : Fin n => zat ys l k) =
              mval D (matE D Ws Winv (ys.getD l [])) := hmat _
          rw [this]; exact b1
        · have : mat ρ u (-(fun k : Fin n => zat ys l k)) =
              mval D (matE D Ws Winv (negV (ys.getD l []))) := by
            rw [← hmat]; congr 1; funext k; rw [zval_negV]; rfl
          rw [this]; exact b2
      Tpos := c10
      net := by
        rintro c hcT ⟨k0, hk0⟩
        obtain ⟨hbox, hval⟩ := ncode_spec T c hcT
        rcases c11 (ncode T c) hbox with hnb | ⟨m, hm⟩
        · exfalso
          apply hnb k0 (List.mem_range.mpr k0.2)
          have := hval k0
          unfold bnd
          simp only [zval] at this
          rcases (abs_eq (by positivity : (0 : ℤ) ≤ T)).mp hk0 with h | h <;> omega
        · refine ⟨m, ?_⟩
          have hcombo : mat ρ u (∑ l, c l • (fun k : Fin n => zat ys l k)) =
              mval D (matE D Ws Winv (combo n ys (ncode T c))) := by
            rw [← hmat]
            congr 1
            funext k
            rw [zval_combo n ys _ k k.2, Finset.sum_apply, Finset.sum_range]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Pi.smul_apply, smul_eq_mul, hval l]
            rfl
          rcases hm with hm | hm
          · left
            rw [hcombo]
            exact hnet _ m hm
          · right
            have : mat ρ u (-∑ l, c l • (fun k : Fin n => zat ys l k)) =
                mval D (matE D Ws Winv (negV (combo n ys (ncode T c)))) := by
              rw [← hmat]
              congr 1
              funext k
              rw [zval_negV, zval_combo n ys _ k k.2, Pi.neg_apply, Finset.sum_apply,
                Finset.sum_range]
              congr 1
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Pi.smul_apply, smul_eq_mul, hval l]
              rfl
            rw [this]
            exact hnet _ m hm }
  intro e he
  exact sound ρ u C e (by rw [mat, he, Units.val_one, map_one])

end Separation

end Ann

end Eliminate

end ExtraVariable

end OrbitReduction

end

end MathlibExt.GroupTheory.MetabelianConjugacy.Internal

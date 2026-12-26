/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import MathlibExt.LinearAlgebra.Matrix.RealJordanForm
public import MathlibExt.LinearAlgebra.Matrix.RealSimilarity
import MathlibExt.LinearAlgebra.Matrix.JordanBlockCounts
import MathlibExt.LinearAlgebra.Matrix.RankMinors
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! # Real Jordan canonical form

Complex conjugation preserves the number of chains of each length. Splitting real blocks and
matching the resulting complex chains gives existence by descent of similarity. The nullity
formula for a conjugate pair follows from the coprimality of its two complex linear factors.
-/

@[expose] public section

namespace WantedExt.LinearAlgebra.RealJordanFormWanted

open MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted (jordanBlock)
open MathlibExt.LinearAlgebra.Matrix.RealJordanForm (IsComplexForm realJordanBlock)

/-- Data for one block in a real Jordan form, including the length of its chain. -/
inductive Block
  | real (a : ℝ) (length : ℕ)
  | pair (a b : ℝ) (length : ℕ)

/-- The real coordinates in a block: one coordinate per chain position for a real
root, and the real and imaginary coordinates at each position for a conjugate pair. -/
def Block.Index : Block → Type
  | .real _ k => Fin k
  | .pair _ _ k => Fin k × Fin 2

/-- The real matrix of one block. -/
noncomputable def Block.matrix (B : Block) : Matrix B.Index B.Index ℝ :=
  match B with
  | .real a k => jordanBlock k a
  | .pair a b k => realJordanBlock k a b

/-- Blocks have positive length. For a pair, the root with positive imaginary part
is used as the representative. -/
def Block.Valid : Block → Prop
  | .real _ k => 0 < k
  | .pair _ b k => 0 < b ∧ 0 < k

/-- An ordered family of valid blocks represents `A` when some real change of basis
conjugates its block diagonal matrix to `A`. -/
def IsRealForm {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (blocks : Fin r → Block) : Prop :=
  (∀ i, (blocks i).Valid) ∧
    ∃ (e : (Σ i, (blocks i).Index) ≃ Fin n) (P : (Matrix (Fin n) (Fin n) ℝ)ˣ),
      A * P.val = P.val * Matrix.reindex e e (Matrix.blockDiagonal' fun i => (blocks i).matrix)

/-- Multiplicity of an exact block in a finite family. -/
noncomputable def multiplicity {r : ℕ} (blocks : Fin r → Block) (B : Block) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => blocks i = B).card

/-- Number of complex Jordan blocks with the specified root and chain length. -/
noncomputable def complexMultiplicity {r : ℕ} (size : Fin r → ℕ) (root : Fin r → ℂ)
    (z : ℂ) (k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => root i = z ∧ size i = k).card

/-- Nullity of the `k`-th power of a real square matrix, acting on column vectors. -/
noncomputable def powerNullity {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℕ :=
  Module.finrank ℝ (LinearMap.ker (Matrix.toLinAlgEquiv' (A ^ k)))

open Matrix Module LinearMap
open scoped ComplexConjugate

noncomputable section

private abbrev indexFintype : (B : Block) → Fintype B.Index
  | .real _ k => inferInstanceAs (Fintype (Fin k))
  | .pair _ _ k => inferInstanceAs (Fintype (Fin k × Fin 2))

private abbrev indexDecEq : (B : Block) → DecidableEq B.Index
  | .real _ k => inferInstanceAs (DecidableEq (Fin k))
  | .pair _ _ k => inferInstanceAs (DecidableEq (Fin k × Fin 2))

attribute [local instance] indexFintype indexDecEq

private abbrev Mat (ι : Type) (K : Type) := Matrix ι ι K

-- Similarity between matrices on different finite coordinate sets includes the relabeling.
private def Rel {ι κ K : Type} [Field K] [Fintype ι] [DecidableEq ι]
    (A : Mat ι K) (B : Mat κ K) : Prop :=
  ∃ (e : κ ≃ ι) (P : (Mat ι K)ˣ), A * P.val = P.val * reindex e e B

private lemma rel_reindex {ι κ K : Type} [Field K] [Fintype ι] [DecidableEq ι]
    {A : Mat ι K} {B : Mat κ K} (e : κ ≃ ι) (h : ∀ i j, A (e i) (e j) = B i j) : Rel A B := by
  refine ⟨e, 1, ?_⟩
  simp only [Units.val_one, mul_one, one_mul]
  ext i j
  simpa using h (e.symm i) (e.symm j)

private lemma rel_unit {ι K : Type} [Field K] [Fintype ι] [DecidableEq ι]
    {A B : Mat ι K} (P : (Mat ι K)ˣ) (h : A * P.val = P.val * B) : Rel A B :=
  ⟨Equiv.refl _, P, h⟩

private lemma rel_trans {ι κ τ K : Type} [Field K] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : Mat ι K} {B : Mat κ K} {C : Mat τ K}
    (h : Rel A B) (g : Rel B C) : Rel A C := by
  obtain ⟨e, P, hp⟩ := h
  obtain ⟨f, Q, hq⟩ := g
  let R := reindexAlgEquiv K K e
  refine ⟨f.trans e, P * Units.map R.toMonoidHom Q, ?_⟩
  change A * (P.val * R Q.val) = P.val * R Q.val * R (reindex f f C)
  have hq' : R B * R Q.val = R Q.val * R (reindex f f C) := by
    simpa only [map_mul] using congrArg R hq
  change A * P.val = P.val * R B at hp
  rw [← mul_assoc, hp, mul_assoc, hq', mul_assoc]

private lemma rel_symm {ι κ K : Type} [Field K] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : Mat ι K} {B : Mat κ K} (h : Rel A B) : Rel B A := by
  obtain ⟨e, P, hp⟩ := h
  let R := reindexAlgEquiv K K e.symm
  have hi : reindex e e B * P⁻¹.val = P⁻¹.val * A := by
    calc
      _ = (P⁻¹.val * (P.val * reindex e e B)) * P⁻¹.val := by simp
      _ = _ := by rw [← hp]; simp [mul_assoc]
  refine ⟨e.symm, Units.map R.toMonoidHom P⁻¹, ?_⟩
  have he : R (reindex e e B) = B := by ext i j; simp [R, reindex_apply, submatrix_apply]
  change B * R P⁻¹.val = R P⁻¹.val * R A
  simpa only [map_mul, he] using congrArg R hi

private lemma rel_map {ι κ K L : Type} [Field K] [Field L] [Fintype ι] [DecidableEq ι]
    {A : Mat ι K} {B : Mat κ K} (h : Rel A B) (φ : K →+* L) : Rel (A.map φ) (B.map φ) := by
  obtain ⟨e, P, hp⟩ := h
  refine ⟨e, Units.map φ.mapMatrix.toMonoidHom P, ?_⟩
  change φ.mapMatrix A * φ.mapMatrix P.val = φ.mapMatrix P.val * φ.mapMatrix (reindex e e B)
  simpa only [map_mul] using congrArg φ.mapMatrix hp

private def labels {s : ℕ} (size : Fin s → ℕ) (root : Fin s → ℂ) (i : Fin s) : ℂ × ℕ :=
  (root i, size i)

private abbrev normal {ι : Type} [DecidableEq ι] (f : ι → ℂ × ℕ) :=
  blockDiagonal' fun i => jordanBlock (f i).2 (f i).1

private lemma map_jordan {K L : Type} [Field K] [Field L] (φ : K →+* L) (z : K) (k : ℕ) :
    (jordanBlock k z).map φ = jordanBlock k (φ z) := by
  ext i j
  simp only [Matrix.map_apply, jordanBlock]
  split_ifs <;> simp

private lemma map_normal {ι : Type} [DecidableEq ι] (f : ι → ℂ × ℕ) (φ : ℂ →+* ℂ) :
    (normal f).map φ = normal (fun i => (φ (f i).1, (f i).2)) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  by_cases h : i = j
  · subst j
    simpa only [normal, map_apply, blockDiagonal'_apply_eq] using
      congrFun (congrFun (map_jordan φ (f i).1 (f i).2) x) y
  · simp [normal, blockDiagonal'_apply, h]

private abbrev op {n : ℕ} (A : Mat (Fin n) ℝ) := toLinAlgEquiv' (A.map Complex.ofRealHom)

private abbrev ν {n : ℕ} (A : Mat (Fin n) ℝ) (z : ℂ) (j : ℕ) :=
  finrank ℂ (ker ((op A - algebraMap ℂ _ z) ^ j))

private def tally {ι α : Type} (f : ι → α) (x : α) := Nat.card {i // f i = x}

private lemma tally_filter {ι α : Type} [Fintype ι] (f : ι → α) (x : α)
    [DecidablePred fun i => f i = x] : tally f x = (Finset.univ.filter fun i => f i = x).card := by
  rw [tally, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma tally_sum {ι α : Type} [Fintype ι] (f : ι → α) (x : α)
    [DecidablePred fun i => f i = x] : tally f x = ∑ i, if f i = x then 1 else 0 := by
  rw [tally_filter]; simp

open Classical in
private lemma real_tally {r : ℕ} (B : Fin r → Block) (b : Block) : multiplicity B b = tally B b :=
  (tally_filter B b).symm

-- The columns of the intertwiner, in their chain order, give the required Jordan basis.
private lemma complex_counts {n : ℕ} {ι : Type} [Finite ι] [DecidableEq ι]
    (A : Mat (Fin n) ℝ) (f : ι → ℂ × ℕ) (hp : ∀ i, 0 < (f i).2)
    (h : Rel (A.map Complex.ofRealHom) (normal f)) (z : ℂ) (k : ℕ) (hk : 0 < k) :
    2 * ν A z k = ν A z (k - 1) + ν A z (k + 1) +
      tally f (z, k) := by
  classical
  let := Fintype.ofFinite ι
  let d i := (f i).2 - 1
  have hd i : d i + 1 = (f i).2 := by dsimp [d]; have := hp i; omega
  let g i := ((f i).1, d i + 1)
  have hfg : f = g := funext fun i => Prod.ext rfl (hd i).symm
  obtain ⟨e, P, hP⟩ := hfg ▸ h
  let b₀ := Pi.basisFun ℂ (Fin n)
  let u := Units.map (toLinAlgEquiv' (R := ℂ) (n := Fin n)).toMonoidHom P
  let w (s : Σ i, Fin (d i + 1)) := P.val.col (e s)
  have hw (s : Σ i, Fin (d i + 1)) : op A (w s) =
      (P.val * reindex e e (normal g)).col (e s) := by
    rw [← hP]
    rfl
  let E := (LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ (Fin n → ℂ)) u
  let B := (b₀.reindex e.symm).map E
  have hB s : B s = w s := by
    change E ((b₀.reindex e.symm) s) = _
    rw [Basis.reindex_apply]
    change P.val.mulVec ((Pi.basisFun ℂ (Fin n)) (e s)) = _
    funext i
    simp [Matrix.mulVec, dotProduct, Pi.basisFun_apply, w, Matrix.col, Pi.single_apply]
  have entry (l : Fin n) (i : ι) (j : Fin (d i + 1)) :
      (op A (w ⟨i, j⟩)) l = ∑ t : Fin (d i + 1), P.val l (e ⟨i, t⟩) *
        jordanBlock (d i + 1) (f i).1 t j := by
    rw [hw]
    change (∑ x, P.val l x * reindex e e (normal g) x (e ⟨i, j⟩)) = _
    rw [← e.sum_comp, Fintype.sum_sigma]
    simp [normal, reindex_apply, submatrix_apply, blockDiagonal'_apply, g]
  have h0 (i : ι) : op A (B ⟨i, 0⟩) = (f i).1 • B ⟨i, 0⟩ := by
    simp only [hB]; ext l; rw [entry]
    simp [jordanBlock, w, Matrix.col, mul_comm]
  have hs (i : ι) (j : Fin (d i)) : op A (B ⟨i, j.succ⟩) =
      (f i).1 • B ⟨i, j.succ⟩ + B ⟨i, j.castSucc⟩ := by
    simp only [hB]; ext l; rw [entry]
    have he (t : Fin (d i + 1)) : t.val + 1 = j.succ.val ↔ t = j.castSucc := by
      simp [Fin.ext_iff]
    have col (t : Fin (d i + 1)) : jordanBlock (d i + 1) (f i).1 t j.succ =
        (if t = j.castSucc then 1 else 0) + (if t = j.succ then (f i).1 else 0) := by
      simp only [jordanBlock, he]; split_ifs <;> simp_all [Fin.ext_iff]
    simp only [col, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib]
    simp [w, Matrix.col, mul_comm, add_comm]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have H := ((op A).jordanBlockCounts_of_chainBasis d (fun i => (f i).1) B h0 hs z j).2.2
  have hf i : ((f i).1 = z ∧ d i = j) ↔ f i = (z, j + 1) := by
    rw [Prod.ext_iff]
    change _ ↔ (f i).1 = z ∧ (f i).2 = j + 1
    rw [← hd i, Nat.add_right_cancel_iff]
  rw [tally_filter]
  simpa only [ν, hf, Nat.succ_sub_one] using H

private lemma diag_off {ι : Type} [DecidableEq ι] {α β : ι → Type} {K : Type} [Zero K]
    (M : ∀ i, Matrix (α i) (β i) K) {i j : ι} (h : i ≠ j) (x : α i) (y : β j) :
    blockDiagonal' M ⟨i, x⟩ ⟨j, y⟩ = 0 := by simp [blockDiagonal'_apply, h]

private lemma rel_diag {ι K : Type} [Field K] [Fintype ι] [DecidableEq ι]
    {α β : ι → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (M : ∀ i, Mat (α i) K) (N : ∀ i, Mat (β i) K) (h : ∀ i, Rel (M i) (N i)) :
    Rel (blockDiagonal' M) (blockDiagonal' N) := by
  choose e P hp using h
  have one_diag : blockDiagonal' (fun i => (1 : Mat (α i) K)) = 1 := by
    ext ⟨i, x⟩ ⟨j, y⟩
    by_cases h : i = j
    · subst j; simp [Matrix.one_apply]
    · simp [diag_off, h, Sigma.ext_iff]
  let D : (Mat (Σ i, α i) K)ˣ :=
    { val := blockDiagonal' (fun i => (P i).val)
      inv := blockDiagonal' (fun i => (P i)⁻¹.val)
      val_inv := by rw [← blockDiagonal'_mul]; simpa only [Units.mul_inv] using one_diag
      inv_val := by rw [← blockDiagonal'_mul]; simpa only [Units.inv_mul] using one_diag }
  let E := Equiv.sigmaCongrRight e
  have he : reindex E E (blockDiagonal' N) =
      blockDiagonal' (fun i => reindex (e i) (e i) (N i)) := by
    ext ⟨i, x⟩ ⟨j, y⟩
    by_cases hij : i = j
    · subst j; simp [E, reindex_apply, submatrix_apply, Equiv.sigmaCongrRight]
    · simp [E, reindex_apply, submatrix_apply, Equiv.sigmaCongrRight, diag_off, hij]
  refine ⟨E, D, ?_⟩
  rw [he]; dsimp only [D, Units.val_mk]
  rw [← blockDiagonal'_mul, ← blockDiagonal'_mul]; exact congrArg blockDiagonal' (funext hp)

private def chainLength : Block → ℕ
  | .real _ k | .pair _ _ k => k

private def pieces : Block → ℕ
  | .real .. => 1
  | .pair .. => 2

private def eigen : (b : Block) → Fin (pieces b) → ℂ
  | .real a _, _ => a
  | .pair a b _, q => ![(a : ℂ) + b * Complex.I, a - b * Complex.I] q

private abbrev label (b : Block) (q : Fin (pieces b)) : ℂ × ℕ := (eigen b q, chainLength b)

private lemma split_one (B : Block) : Rel (B.matrix.map Complex.ofRealHom) (normal (label B)) := by
  cases B with
  | real a k =>
    let e : (Σ _ : Fin 1, Fin k) ≃ Fin k :=
      ⟨fun x => x.2, fun j => ⟨0, j⟩, fun ⟨i, j⟩ => by obtain rfl := Subsingleton.elim i 0; rfl,
        fun _ => rfl⟩
    apply rel_reindex e
    rintro ⟨q, i⟩ ⟨p, j⟩
    have h : p = q := Subsingleton.elim p q
    subst p
    change (jordanBlock k a).map Complex.ofRealHom i j =
      blockDiagonal' (fun _ : Fin 1 => jordanBlock k (a : ℂ)) ⟨q, i⟩ ⟨q, j⟩
    rw [blockDiagonal'_apply_eq, map_jordan]
    rfl
  | pair a b k =>
    obtain ⟨_, ⟨U, rfl⟩, hu⟩ :=
      MathlibExt.LinearAlgebra.Matrix.RealJordanForm.realJordanBlock_complex_split k a b
    apply rel_trans (rel_unit U hu)
    let e : (Σ _ : Fin 2, Fin k) ≃ (Fin k × Fin 2) :=
      ⟨fun x => (x.2, x.1), fun x => ⟨x.2, x.1⟩, fun _ => rfl, fun _ => rfl⟩
    apply rel_reindex e
    rintro ⟨q, i⟩ ⟨p, j⟩
    let N (t : Fin 2) := jordanBlock k (![(a : ℂ) + b * Complex.I, a - b * Complex.I] t)
    change blockDiagonal N (i, q) (j, p) = blockDiagonal' N ⟨q, i⟩ ⟨p, j⟩
    by_cases h : q = p
    · subst p; rw [blockDiagonal'_apply_eq]; simp
    · simp [blockDiagonal_apply', blockDiagonal'_apply, h]


private abbrev expanded {ι : Type} (B : ι → Block) (x : Σ i, Fin (pieces (B i))) :=
  label (B x.1) x.2

private lemma split_family {r : ℕ} (B : Fin r → Block) :
    Rel ((blockDiagonal' (fun i => (B i).matrix)).map Complex.ofRealHom) (normal (expanded B)) := by
  have he : (blockDiagonal' (fun i => (B i).matrix)).map Complex.ofRealHom =
      blockDiagonal' (fun i => (B i).matrix.map Complex.ofRealHom) := by
    ext ⟨i, x⟩ ⟨j, y⟩; by_cases h : i = j
    · subst j; simp
    · simp [diag_off, h]
  rw [he]; apply rel_trans (rel_diag _ _ (fun i => split_one (B i)))
  apply rel_reindex (Equiv.sigmaAssoc (fun i (_ : Fin (pieces (B i))) => Fin (chainLength (B i))))
  rintro ⟨⟨i, q⟩, x⟩ ⟨⟨j, p⟩, y⟩
  by_cases hij : i = j
  · subst j; by_cases h : q = p
    · subst p; simp [normal, Equiv.sigmaAssoc, expanded]
    · have h' : (⟨i, q⟩ : Σ i, Fin (pieces (B i))) ≠ ⟨i, p⟩ := by simpa using h
      simp [normal, Equiv.sigmaAssoc, diag_off, h, h']
  · have h' : (⟨i, q⟩ : Σ i, Fin (pieces (B i))) ≠ ⟨j, p⟩ :=
      fun h => hij (congrArg Sigma.fst h)
    simp [normal, Equiv.sigmaAssoc, diag_off, hij, h']

private lemma valid_length {b : Block} (h : b.Valid) : 0 < chainLength b := by
  cases b with
  | real => exact h
  | pair => exact h.2

private lemma complex_of_real {n r : ℕ} {A : Mat (Fin n) ℝ} {B : Fin r → Block}
    (h : IsRealForm A B) : Rel (A.map Complex.ofRealHom) (normal (expanded B)) :=
  rel_trans (rel_map h.2 Complex.ofRealHom) (split_family B)

private lemma real_of_complex {n r : ℕ} {A : Mat (Fin n) ℝ} {B : Fin r → Block}
    (hv : ∀ i, (B i).Valid) (h : Rel (A.map Complex.ofRealHom) (normal (expanded B))) :
    IsRealForm A B := by
  obtain ⟨e, P, hP⟩ := rel_trans h (rel_symm (split_family B))
  exact ⟨hv, e, real_similarity_of_complex_similarity A _ ⟨P, hP⟩⟩

private lemma same_counts {n : ℕ} {ι κ : Type} [Finite ι] [Finite κ] [DecidableEq ι]
    [DecidableEq κ] {A : Mat (Fin n) ℝ} {f : ι → ℂ × ℕ} {g : κ → ℂ × ℕ}
    (hf : ∀ i, 0 < (f i).2) (hg : ∀ i, 0 < (g i).2)
    (h : Rel (A.map Complex.ofRealHom) (normal f)) (h' : Rel (A.map Complex.ofRealHom) (normal g))
    (x : ℂ × ℕ) : tally f x = tally g x := by
  obtain ⟨z, k⟩ := x
  by_cases hk : 0 < k
  · have h₁ := complex_counts A f hf h z k hk
    have h₂ := complex_counts A g hg h' z k hk
    omega
  · have hz : ∀ {ι : Type} [Finite ι] (p : ι → ℂ × ℕ), (∀ i, 0 < (p i).2) →
          tally p (z, k) = 0 := by
      intro ι _ p hp
      let : IsEmpty {i // p i = (z, k)} := ⟨fun ⟨i, hi⟩ => by
        have hki : (p i).2 = k := congrArg Prod.snd hi
        have := hp i; omega⟩
      simp [tally]
    rw [hz f hf, hz g hg]

open Classical in
private lemma rel_of_counts {ι κ : Type} [Fintype ι] [Finite κ] [DecidableEq ι] [DecidableEq κ]
    (f : ι → ℂ × ℕ) (g : κ → ℂ × ℕ) (h : ∀ x, tally f x = tally g x) :
    Rel (normal f) (normal g) := by
  let := Fintype.ofFinite κ
  let φ (x : ℂ × ℕ) : {j // g j = x} ≃ {i // f i = x} :=
    Fintype.equivOfCardEq (by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; exact (h x).symm)
  let e := (Equiv.sigmaFiberEquiv g).symm.trans
    ((Equiv.sigmaCongrRight φ).trans (Equiv.sigmaFiberEquiv f))
  have he j : f (e j) = g j := (φ (g j) ⟨j, rfl⟩).property
  have hg : g = f ∘ e := funext fun j => (he j).symm
  rw [hg]
  let E : (Σ j, Fin (f (e j)).2) ≃ (Σ i, Fin (f i).2) :=
    Equiv.sigmaCongr e fun j => Equiv.refl (Fin (f (e j)).2)
  apply rel_reindex E
  rintro ⟨i, x⟩ ⟨j, y⟩
  change normal f ⟨e i, x⟩ ⟨e j, y⟩ = normal (f ∘ e) ⟨i, x⟩ ⟨j, y⟩
  by_cases hij : i = j
  · subst j; simp only [normal, blockDiagonal'_apply_eq]; rfl
  · simp [normal, blockDiagonal'_apply, hij]

private def canonical (z : ℂ) (k : ℕ) : Block :=
  if z.im = 0 then .real z.re k else .pair z.re |z.im| k

private lemma canonical_conj (z : ℂ) (k : ℕ) : canonical (conj z) k = canonical z k := by
  simp [canonical]

private lemma canonical_valid (z : ℂ) {k : ℕ} (hk : 0 < k) : (canonical z k).Valid := by
  unfold canonical; split_ifs with h
  · exact hk
  · exact ⟨abs_pos.mpr h, hk⟩

private lemma canonical_inj {z w : ℂ} {k l : ℕ} (hz : 0 ≤ z.im) (hw : 0 ≤ w.im) :
    canonical z k = canonical w l ↔ (z, k) = (w, l) := by
  simp only [canonical, abs_of_nonneg hz, abs_of_nonneg hw, Prod.mk.injEq, Complex.ext_iff]
  split_ifs <;> simp_all <;> grind

open Classical in
private lemma tally_piece (B : Block) (hv : B.Valid) (z : ℂ) (k : ℕ) :
    (∑ q, if label B q = (z, k) then 1 else 0 : ℕ) = if B = canonical z k then 1 else 0 := by
  cases B with
  | real a l =>
    change (∑ _ : Fin 1, if ((a : ℂ), l) = (z, k) then 1 else 0 : ℕ) = _
    simp only [Fin.sum_univ_one, canonical, Prod.mk.injEq, Complex.ext_iff, Complex.ofReal_re,
      Complex.ofReal_im]; split_ifs <;> simp_all
  | pair a b l =>
    have hb : 0 < b := hv.1
    change (∑ q : Fin 2, if (![(a : ℂ) + b * Complex.I, a - b * Complex.I] q, l) = (z, k)
      then 1 else 0 : ℕ) = _
    rw [Fin.sum_univ_two]
    change (if ((a : ℂ) + b * Complex.I, l) = (z, k) then 1 else 0) +
      (if ((a : ℂ) - b * Complex.I, l) = (z, k) then 1 else 0 : ℕ) = _
    simp only [Prod.mk.injEq, Complex.ext_iff, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero,
      zero_add, zero_sub]
    rcases lt_trichotomy z.im 0 with h | h | h
    · split_ifs <;> simp_all [canonical, h.ne, abs_of_neg h] <;> grind
    · split_ifs <;> simp_all [canonical]
    · split_ifs <;> simp_all [canonical, h.ne', abs_of_pos h] <;> grind

open Classical in
private lemma tally_expanded {r : ℕ} (B : Fin r → Block) (hv : ∀ i, (B i).Valid) (z : ℂ) (k : ℕ) :
    tally (expanded B) (z, k) = multiplicity B (canonical z k) := by
  rw [real_tally, tally_sum, tally_sum, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => tally_piece (B i) (hv i) z k

open Classical in
private lemma conj_counts {n : ℕ} {ι : Type} [Finite ι] [DecidableEq ι] (A : Mat (Fin n) ℝ)
    (f : ι → ℂ × ℕ) (hf : ∀ i, 0 < (f i).2) (h : Rel (A.map Complex.ofRealHom) (normal f))
    (z : ℂ) (k : ℕ) : tally f (conj z, k) = tally f (z, k) := by
  let := Fintype.ofFinite ι
  let g i := (conj (f i).1, (f i).2)
  have hr : (A.map Complex.ofRealHom).map (starRingEnd ℂ) = A.map Complex.ofRealHom := by
    ext i j; simp
  have hg : Rel (A.map Complex.ofRealHom) (normal g) := by
    simpa only [hr, map_normal, g] using rel_map h (starRingEnd ℂ)
  have eq := same_counts (f := f) (g := g) hf hf h hg (conj z, k)
  rw [eq, tally_filter, tally_filter]
  apply congrArg Finset.card; apply Finset.filter_congr; intro i _
  simp only [g, Prod.ext_iff]; exact and_congr_left' (starRingEnd ℂ).injective.eq_iff

open Classical in
private lemma exists_real {n : ℕ} (A : Mat (Fin n) ℝ) :
    ∃ (r : ℕ) (B : Fin r → Block), IsRealForm A B := by
  obtain ⟨s, size, root, hf, h⟩ :=
    MathlibExt.LinearAlgebra.Matrix.RealJordanForm.exists_complexForm A
  let f := labels size root
  have H : Rel (A.map Complex.ofRealHom) (normal f) := h
  let I := {i : Fin s // 0 ≤ (root i).im}
  let e := Fintype.equivFin I
  let B (j : Fin (Fintype.card I)) := canonical (root (e.symm j).val) (size (e.symm j).val)
  have hv j : (B j).Valid := canonical_valid _ (hf _)
  have count (z : ℂ) (k : ℕ) (hz : 0 ≤ z.im) : multiplicity B (canonical z k) = tally f (z, k) := by
    rw [real_tally]; apply Nat.card_congr
    refine { toFun := fun j =>
               ⟨(e.symm j.val).val, (canonical_inj (e.symm j.val).property hz).mp j.property⟩
             invFun := fun i => ?_
             left_inv := ?_
             right_inv := ?_ }
    · have hi : root i.val = z := congrArg Prod.fst i.property
      let t : I := ⟨i.val, by rw [hi]; exact hz⟩
      refine ⟨e t, ?_⟩; simp only [B, Equiv.symm_apply_apply]
      exact (canonical_inj t.property hz).mpr i.property
    · intro j; apply Subtype.ext; simp
    · intro i; apply Subtype.ext; simp
  refine ⟨_, B, real_of_complex hv (rel_trans H (rel_of_counts f (expanded B) ?_))⟩
  rintro ⟨z, k⟩; rw [tally_expanded B hv]
  by_cases hz : 0 ≤ z.im
  · exact (count z k hz).symm
  · rw [← canonical_conj z k, count (conj z) k (by simp; linarith)]
    exact (conj_counts A f hf H z k).symm

open Polynomial

private lemma real_complex_nullity {n : ℕ} (M : Mat (Fin n) ℝ) :
    finrank ℝ (ker (toLinAlgEquiv' M)) = finrank ℂ (ker (op M)) := by
  have hR := finrank_range_add_finrank_ker (toLinAlgEquiv' M)
  have hC := finrank_range_add_finrank_ker (op M)
  change finrank ℝ M.mulVecLin.range + _ = _ at hR
  change finrank ℂ (M.map Complex.ofRealHom).mulVecLin.range + _ = _ at hC
  rw [Matrix.finrank_range_mulVecLin] at hR hC
  have eq : (M.map Complex.ofRealHom).rank = M.rank := by
    apply le_antisymm
    · obtain ⟨r, c, h⟩ := ((M.map Complex.ofRealHom).isGreatest_rank_minors).1
      apply M.le_rank_of_det_submatrix_ne_zero r c
      rw [submatrix_map] at h
      change (Complex.ofRealHom.mapMatrix (M.submatrix r c)).det ≠ 0 at h
      rw [← Complex.ofRealHom.map_det] at h
      exact fun hz => h (by rw [hz, map_zero])
    · obtain ⟨r, c, h⟩ := M.isGreatest_rank_minors.1
      apply (M.map Complex.ofRealHom).le_rank_of_det_submatrix_ne_zero r c
      rw [submatrix_map]; change (Complex.ofRealHom.mapMatrix (M.submatrix r c)).det ≠ 0
      rw [← Complex.ofRealHom.map_det]; exact Complex.ofReal_ne_zero.mpr h
  simp only [Module.finrank_fin_fun] at hC hR; omega

private lemma op_pow {n : ℕ} (A : Mat (Fin n) ℝ) (k : ℕ) : op (A ^ k) = op A ^ k := by
  change toLinAlgEquiv' (Complex.ofRealHom.mapMatrix (A ^ k)) = _
  rw [map_pow, map_pow, RingHom.mapMatrix_apply]

private lemma op_scalar {n : ℕ} (a : ℝ) : op (a • (1 : Mat (Fin n) ℝ)) =
    algebraMap ℂ (Module.End ℂ (Fin n → ℂ)) (a : ℂ) := by
  have he : (a • (1 : Mat (Fin n) ℝ)).map Complex.ofRealHom =
      algebraMap ℂ (Mat (Fin n) ℂ) (a : ℂ) := by
    ext i j; by_cases h : i = j <;> simp [Algebra.algebraMap_eq_smul_one, h]
  let e : Mat (Fin n) ℂ ≃ₐ[ℂ] Module.End ℂ (Fin n → ℂ) := Matrix.toLinAlgEquiv'
  change e ((a • (1 : Mat (Fin n) ℝ)).map Complex.ofRealHom) = _
  exact (congrArg (fun M => e M) he).trans (e.commutes (a : ℂ))

private lemma op_sub {n : ℕ} (A : Mat (Fin n) ℝ) (a : ℝ) :
    op (A - a • 1) = op A - algebraMap ℂ _ (a : ℂ) := by
  change toLinAlgEquiv' (Complex.ofRealHom.mapMatrix (A - a • 1)) = _
  rw [map_sub, map_sub, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, ← op_scalar a]

private lemma real_shift {n : ℕ} (A : Mat (Fin n) ℝ) (a : ℝ) (k : ℕ) :
    powerNullity (A - a • 1) k = ν A (a : ℂ) k := by
  unfold powerNullity; rw [real_complex_nullity, op_pow, op_sub]

private lemma dim_ker_mul {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) (p q : ℂ[X]) (hc : IsCoprime p q) :
    finrank ℂ (ker (aeval T (p * q))) =
      finrank ℂ (ker (aeval T p)) + finrank ℂ (ker (aeval T q)) := by
  have hsup : ker (aeval T p) ⊔ ker (aeval T q) = ker (aeval T (p*q)) :=
    Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime T hc
  have hbot : ker (aeval T p) ⊓ ker (aeval T q) = ⊥ :=
    (Polynomial.disjoint_ker_aeval_of_isCoprime T hc).eq_bot
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (ker (aeval T p)) (ker (aeval T q))
  rw [hsup, hbot] at hh; simpa using hh

private lemma quadratic_nullity {n : ℕ} (A : Mat (Fin n) ℝ) (a b : ℝ) (hb : 0 < b) (k : ℕ) :
    powerNullity ((A - a • 1) ^ 2 + b ^ 2 • 1) k =
      ν A ((a : ℂ) + b * Complex.I) k + ν A ((a : ℂ) - b * Complex.I) k := by
  let z := (a : ℂ) + b * Complex.I
  let w := (a : ℂ) - b * Complex.I
  have hne : z ≠ w := by
    intro he; have := congrArg Complex.im he; simp [z, w, Complex.mul_im] at this; linarith
  let p : ℂ[X] := X - C z
  let q : ℂ[X] := X - C w
  have hc : IsCoprime p q := Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit
  have hpoly : (X - C (a : ℂ)) ^ 2 + C ((b : ℂ) ^ 2) = p * q := by
    simp only [p, q, z, w, map_add, map_sub, map_mul, map_pow];
    have hI : C Complex.I ^ 2 = (-1 : ℂ[X]) := by rw [← map_pow, Complex.I_sq, map_neg, map_one]
    linear_combination (C (b : ℂ)) ^ 2 * hI
  let T := op A
  have hop : op ((A - a • 1) ^ 2 + b ^ 2 • 1) = aeval T (p * q) := by
    rw [← hpoly]; simp only [map_add, map_pow, map_sub, aeval_X, aeval_C]
    change toLinAlgEquiv' (Complex.ofRealHom.mapMatrix (_ + _)) = _
    rw [map_add, map_add]; congr 1
    · exact (op_pow _ _).trans (congrArg (· ^ 2) (op_sub A a))
    · rw [← map_pow, ← Complex.ofReal_pow]
      exact op_scalar (n := n) (b ^ 2)
  unfold powerNullity; rw [real_complex_nullity, op_pow, hop, ← map_pow, mul_pow]
  have ep : aeval T (p ^ k) = (T - algebraMap ℂ _ z) ^ k := by rw [map_pow]; simp [p]
  have eq : aeval T (q ^ k) = (T - algebraMap ℂ _ w) ^ k := by rw [map_pow]; simp [q]
  have d := dim_ker_mul T (p ^ k) (q ^ k) (hc.pow_left.pow_right)
  rw [ep, eq] at d; exact d

open Classical in
private lemma complex_tally {s : ℕ} (size : Fin s → ℕ) (root : Fin s → ℂ) (z : ℂ) (k : ℕ) :
    complexMultiplicity size root z k = tally (labels size root) (z, k) := by
  rw [tally_filter]; unfold complexMultiplicity; congr 1

private lemma canonical_real (a : ℝ) (k : ℕ) : canonical (a : ℂ) k = .real a k := by
  simp [canonical]

private lemma canonical_pair (a b : ℝ) (hb : 0 < b) (k : ℕ) :
    canonical ((a : ℂ) + b * Complex.I) k = .pair a b k ∧
    canonical ((a : ℂ) - b * Complex.I) k = .pair a b k := by
  simp [canonical, Complex.mul_im, Complex.mul_re, hb.ne', abs_of_pos hb]

/-- **Real Jordan form.** A real endomorphism has a basis with real Jordan blocks and
real blocks for conjugate pairs. In *every* such presentation, at a positive length `k`,
the number of real blocks at `a` is `2 dₖ - dₖ₋₁ - dₖ₊₁`, where `dⱼ` is the nullity of
`(A - a I)^j`. For `b > 0`, twice the number of conjugate-pair blocks at `a ± b I` is
`2 Dₖ - Dₖ₋₁ - Dₖ₊₁`, where `Dⱼ` is the nullity of `((A - a I)^2 + b^2 I)^j`.
Every complex Jordan presentation of the same matrix gives the same multiplicity at a
real root, and one block at each of the two conjugate roots for every real conjugate-pair block.

Source: J. Labute, *The real Jordan canonical form and the rational canonical form*,
MATH 251, the theorem on the real Jordan canonical form. -/
public theorem real_jordan_form {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (∃ (r : ℕ) (blocks : Fin r → Block), IsRealForm A blocks) ∧
    ∀ {r : ℕ} (blocks : Fin r → Block), IsRealForm A blocks →
      (∀ (a : ℝ) (k : ℕ), 0 < k →
        let d := powerNullity (A - a • (1 : Matrix (Fin n) (Fin n) ℝ))
        2 * d k = d (k - 1) + d (k + 1) + multiplicity blocks (.real a k)) ∧
      (∀ (a b : ℝ) (k : ℕ), 0 < b → 0 < k →
        let d := powerNullity ((A - a • (1 : Matrix (Fin n) (Fin n) ℝ)) ^ 2 +
          b ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))
        2 * d k = d (k - 1) + d (k + 1) + 2 * multiplicity blocks (.pair a b k)) ∧
      ∀ {s : ℕ} (size : Fin s → ℕ) (root : Fin s → ℂ), IsComplexForm A size root →
        (∀ (a : ℝ) (k : ℕ),
          complexMultiplicity size root (a : ℂ) k = multiplicity blocks (.real a k)) ∧
        ∀ (a b : ℝ) (k : ℕ), 0 < b →
          complexMultiplicity size root ((a : ℂ) + b * Complex.I) k =
            multiplicity blocks (.pair a b k) ∧
          complexMultiplicity size root ((a : ℂ) - b * Complex.I) k =
            multiplicity blocks (.pair a b k) := by
  classical
  refine ⟨exists_real A, ?_⟩
  intro r blocks h
  let f := expanded blocks
  have hf (i) : 0 < (f i).2 := valid_length (h.1 i.1)
  have H := complex_of_real h
  have count (z : ℂ) (k : ℕ) (hk : 0 < k) : 2 * ν A z k = ν A z (k - 1) + ν A z (k + 1) +
      multiplicity blocks (canonical z k) := by
    rw [← tally_expanded blocks h.1]
    exact complex_counts A f hf H z k hk
  refine ⟨?_, ?_, ?_⟩
  · intro a k hk
    simpa only [real_shift, canonical_real] using count (a : ℂ) k hk
  · intro a b k hb hk
    dsimp only; simp only [quadratic_nullity A a b hb]
    obtain ⟨hz, hw⟩ := canonical_pair a b hb k
    have h₁ := count ((a : ℂ) + b * Complex.I) k hk
    have h₂ := count ((a : ℂ) - b * Complex.I) k hk
    rw [hz] at h₁; rw [hw] at h₂; omega
  · intro s size root hc
    have eq (z : ℂ) (k : ℕ) : complexMultiplicity size root z k =
        multiplicity blocks (canonical z k) := by
      rw [complex_tally, ← tally_expanded blocks h.1]
      exact same_counts (f := labels size root) (g := f) hc.1 hf hc.2 H _
    refine ⟨fun a k => by rw [eq, canonical_real], ?_⟩
    intro a b k hb
    simp only [eq, (canonical_pair a b hb k).1, (canonical_pair a b hb k).2, and_self]

end

end WantedExt.LinearAlgebra.RealJordanFormWanted

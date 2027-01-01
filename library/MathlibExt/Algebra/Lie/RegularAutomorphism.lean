/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Lie.Solvable
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import MathlibExt.Algebra.Lie.BaseChange

/-!
# Lie rings with a regular automorphism of finite order

An automorphism of a Lie ring is regular if `0` is its only fixed point. This file formalizes the
theorem of V. A. Kreknin that a Lie ring with a regular automorphism of finite order `n` is
solvable, of derived length at most `2 ^ n - 2`.

## Main result

* `LieAlgebra.derivedSeries_eq_bot_of_regular_automorphism`

## Outline of the proof

* *The graded form of Kreknin's theorem.* Let `X a`, for `a` modulo `n`, be additive subgroups of a
  Lie ring such that brackets of elements of `X a` and `X b` lie in `X (a + b)`, and let `X 0 = 0`.
  The sum of the components need not be direct. The brackets of homogeneous elements span a family
  of the same kind. After `2 ^ k - 1` such steps the family lies in the smallest one that is closed
  under brackets and contains the components of degrees `k + 1, …, n - 1` of `X`, so it vanishes
  after `2 ^ (n - 1) - 1` steps.
* *Eigenvectors.* Let `R` be the ring of algebraic integers and `ζ` a primitive `n`th root of unity
  in it. In `R ⊗ L`, the element `n • (1 ⊗ y)` is a sum of eigenvectors of the automorphism for the
  eigenvalues `ζ ^ a`, and only `0` belongs to the eigenvalue `1`. As `R` is faithfully flat over
  `ℤ`, the term `2 ^ (n - 1) - 1` of the derived series of `L` is killed by a power of `n`.
* *Torsion.* If a prime `p` divides `n`, the `p`th power of the automorphism fixes no nonzero
  element of `p`-power order. By induction on `n`, these elements form an ideal of derived length at
  most `2 ^ (n / p) - 2`. Hence `2 ^ (n - 1) - 1` further steps of the derived series lead to `0`.

## References

* V. A. Kreknin, *Solvability of Lie algebras with a regular automorphism of finite period*,
  Dokl. Akad. Nauk SSSR 150 (1963), 467–469; English translation in Soviet Math. Dokl. 4 (1963),
  683–685
-/

open scoped TensorProduct NumberField

namespace LieAlgebra

/-! ### Families of additive subgroups graded by a cyclic group -/

section Graded

variable {L : Type*} [LieRing L] {n : ℕ} {X Y : ZMod n → AddSubgroup L}

/-- In degree `k`, the additive span of the brackets of elements of `X i` and `X j`, `i + j = k`. -/
private def derived (X : ZMod n → AddSubgroup L) : ZMod n → AddSubgroup L := fun k =>
  .closure {z | ∃ i j, i + j = k ∧ ∃ x ∈ X i, ∃ y ∈ X j, ⁅x, y⁆ = z}

private lemma lie_mem_derived {i j : ZMod n} {x y : L} (hx : x ∈ X i) (hy : y ∈ X j) :
    ⁅x, y⁆ ∈ derived X (i + j) :=
  AddSubgroup.subset_closure ⟨i, j, rfl, x, hx, y, hy, rfl⟩

private lemma derived_apply_le {k : ZMod n} {S : AddSubgroup L}
    (h : ∀ i j, i + j = k → ∀ x ∈ X i, ∀ y ∈ X j, ⁅x, y⁆ ∈ S) : derived X k ≤ S := by
  refine (AddSubgroup.closure_le _).mpr ?_
  rintro _ ⟨i, j, hk, x, hx, y, hy, rfl⟩
  exact h i j hk x hx y hy

private lemma derived_mono : Monotone (derived : (ZMod n → AddSubgroup L) → _) :=
  fun _ _ h _ => derived_apply_le fun i j hk _ hx _ hy => hk ▸ lie_mem_derived (h i hx) (h j hy)

private lemma lie_mem_iSup_derived {u v : L} (hu : u ∈ ⨆ i, X i) (hv : v ∈ ⨆ i, X i) :
    ⁅u, v⁆ ∈ ⨆ i, derived X i := by
  refine AddSubgroup.iSup_induction (C := (⁅·, v⁆ ∈ _)) X hu (fun i x hx => ?_)
    (by rw [zero_lie]; exact zero_mem _) (fun x y hx hy => by rw [add_lie]; exact add_mem hx hy)
  refine AddSubgroup.iSup_induction (C := (⁅x, ·⁆ ∈ _)) X hv (fun j y hy => ?_)
    (by rw [lie_zero]; exact zero_mem _) (fun y z hy hz => by rw [lie_add]; exact add_mem hy hz)
  exact AddSubgroup.mem_iSup_of_mem _ (lie_mem_derived hx hy)

/-- The least family that is closed under brackets and contains the components of `X` of degree at
least `k`. -/
private def tail (X : ZMod n → AddSubgroup L) (k : ℕ) : ZMod n → AddSubgroup L :=
  sInf {Y | derived Y ≤ Y ∧ ∀ j, k ≤ j.val → X j ≤ Y j}

private lemma tail_le {k : ℕ} (hY : derived Y ≤ Y) (h : ∀ j, k ≤ j.val → X j ≤ Y j) :
    tail X k ≤ Y :=
  sInf_le ⟨hY, h⟩

private lemma derived_tail_le (X : ZMod n → AddSubgroup L) (k : ℕ) :
    derived (tail X k) ≤ tail X k :=
  le_sInf fun _ hY => (derived_mono (sInf_le hY)).trans hY.1

private lemma le_tail {k : ℕ} {j : ZMod n} (hj : k ≤ j.val) : X j ≤ tail X k j := by
  rw [tail, sInf_apply]
  exact le_iInf fun Y => Y.2.2 j hj

variable [NeZero n]

/-- In degree `k`, the brackets of elements of `tail X k` lie in `tail X (k + 1)`. -/
private lemma derived_tail_apply_le (hX : derived X ≤ X) (h0 : X 0 = ⊥) (d : ZMod n) :
    derived (tail X d.val) d ≤ tail X (d.val + 1) d := by
  let W : ZMod n → AddSubgroup L := fun j =>
    { carrier := {y | y ∈ tail X d.val j ∧
        ∀ i, i + j = d → ∀ u ∈ tail X d.val i, ⁅u, y⁆ ∈ tail X (d.val + 1) d}
      zero_mem' := ⟨zero_mem _, fun i _ u _ => by rw [lie_zero]; exact zero_mem _⟩
      add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1, fun i hi u hu => by
        rw [lie_add]; exact add_mem (ha.2 i hi u hu) (hb.2 i hi u hu)⟩
      neg_mem' := fun ha => ⟨neg_mem ha.1, fun i hi u hu => by
        rw [lie_neg]; exact neg_mem (ha.2 i hi u hu)⟩ }
  have mem {k : ℕ} {a b : ZMod n} {y z : L} (hy : y ∈ tail X k a) (hz : z ∈ tail X k b) :
      ⁅y, z⁆ ∈ tail X k (a + b) := derived_tail_le X k _ (lie_mem_derived hy hz)
  suffices h : tail X d.val ≤ W from
    derived_apply_le fun i j hij u hu y hy => (h j hy).2 i hij u hu
  refine tail_le (fun c => derived_apply_le ?_)
    fun j hj y hy => ⟨le_tail hj hy, fun i hi u hu => ?_⟩
  · rintro a b rfl y hy z hz
    refine ⟨mem hy.1 hz.1, fun i hi u hu => ?_⟩
    rw [leibniz_lie, ← lie_skew y]
    exact add_mem (hz.2 _ (by rw [add_assoc, hi]) _ (mem hu hy.1))
      (neg_mem (hy.2 _ (by rw [add_right_comm, add_assoc, hi]) _ (mem hu hz.1)))
  · have hu' : u ∈ X i := tail_le hX (fun _ _ => le_rfl) i hu
    obtain rfl | h := eq_or_ne i 0
    · rw [h0, AddSubgroup.mem_bot] at hu'
      rw [hu', zero_lie]
      exact zero_mem _
    · have hi' := Nat.pos_of_ne_zero ((ZMod.val_ne_zero i).mpr h)
      have hd : d.val + 1 ≤ i.val ∧ d.val + 1 ≤ j.val := by
        have h1 := ZMod.val_lt i
        have h2 := ZMod.val_lt j
        rcases lt_or_ge (i.val + j.val) n with h | h
        · rw [← hi, ZMod.val_add_of_lt h] at hj; omega
        · rw [← hi, ZMod.val_add_of_le h]; omega
      rw [← hi] at hd ⊢
      exact mem (le_tail hd.1 hu') (le_tail hd.2 hy)

/-- After `2 ^ k - 1` steps, a family with `X 0 = 0` lies in `tail X (k + 1)`. -/
private lemma iterate_derived_le (k : ℕ) (hX : derived X ≤ X) (h0 : X 0 = ⊥) :
    derived^[2 ^ k - 1] X ≤ tail X (k + 1) := by
  induction k generalizing X with
  | zero =>
    intro i
    obtain rfl | h := eq_or_ne i 0
    · exact h0.le.trans bot_le
    · exact le_tail (Nat.pos_of_ne_zero ((ZMod.val_ne_zero i).mpr h))
  | succ k ih =>
    have hm : 2 ^ (k + 1) - 1 = 2 ^ k - 1 + (2 ^ k - 1 + 1) := by
      have := Nat.one_le_two_pow (n := k)
      omega
    have hanti := derived_mono.antitone_iterate_of_map_le hX
    have h : derived^[2 ^ k - 1 + 1] X ≤ X := hanti (Nat.zero_le _)
    rw [hm, Function.iterate_add_apply]
    refine (ih ?_ (le_bot_iff.mp ((h 0).trans h0.le))).trans
      (tail_le (derived_tail_le X _) fun j hj => ?_)
    · rw [← Function.iterate_succ_apply' derived]
      exact hanti (Nat.le_succ _)
    · obtain hj | hj := hj.eq_or_lt
      · rw [Function.iterate_succ_apply', hj]
        exact (derived_mono (hj ▸ ih hX h0) j).trans (derived_tail_apply_le hX h0 j)
      · exact (h j).trans (le_tail hj)

/-- A family with `X 0 = 0` vanishes after `2 ^ (n - 1) - 1` steps. -/
private lemma iterate_derived_eq_bot (hX : derived X ≤ X) (h0 : X 0 = ⊥) :
    derived^[2 ^ (n - 1) - 1] X = ⊥ := by
  refine le_bot_iff.mp ((iterate_derived_le (n - 1) hX h0).trans
    (tail_le (fun k => ?_) fun j hj => ?_))
  · refine derived_apply_le fun i j _ x hx y _ => ?_
    rw [AddSubgroup.mem_bot.mp hx, zero_lie]
    exact zero_mem _
  · have := ZMod.val_lt j
    omega

end Graded

/-! ### Eigenvectors after an extension of scalars -/

/-- If `f^[n] z = z`, then `n • z` is a sum of eigenvectors of `f` for `n`th roots of unity. -/
private lemma exists_sum_eigenvectors {n : ℕ} [NeZero n] {R M : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] {ψ : AddChar (ZMod n) R} (hψ : ψ.IsPrimitive) (f : M →ₗ[R] M)
    {z : M} (hz : f^[n] z = z) :
    ∃ e : ZMod n → M, (∀ a, f (e a) = ψ a • e a) ∧ ∑ a, e a = n • z := by
  refine ⟨fun a => ∑ s : ZMod n, ψ (a * -s) • f^[s.val] z, fun a => ?_, ?_⟩
  · rw [map_sum, Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.addRight 1) _ _ fun s => ?_
    have h : f^[(s + 1).val] z = f (f^[s.val] z) := by
      rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod,
        (show Function.IsPeriodicPt f n z from hz).iterate_mod_apply, Function.iterate_succ_apply']
    rw [Equiv.coe_addRight, h, map_smul, smul_smul, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  · rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, AddChar.sum_mulShift _ hψ]
    rw [Finset.sum_eq_single 0 (fun s _ hs => by simp [hs]) (by simp)]
    simp [Nat.cast_smul_eq_nsmul]

private lemma map_lie_eq_smul {R M : Type*} [CommRing R] [LieRing M] [LieAlgebra R M]
    (f : M →ₗ⁅R⁆ M) {a b : R} {z w : M} (hz : f z = a • z) (hw : f w = b • w) :
    f ⁅z, w⁆ = (a * b) • ⁅z, w⁆ := by
  rw [LieHom.map_lie, hz, hw, smul_lie, lie_smul, smul_smul]

/-- Suppose that `c • f x` lies in `S 0` for `x ∈ I`, and that brackets of elements of `S m` lie in
`S (m + 1)`. Then `c ^ 2 ^ m • f x` lies in `S m` for `x` in the term `m` of the derived series of
`I`. -/
private lemma pow_smul_map_mem {L M : Type*} [LieRing L] [LieRing M] {f : L →+ M}
    (hf : ∀ x y, f ⁅x, y⁆ = ⁅f x, f y⁆) {S : ℕ → AddSubgroup M}
    (hS : ∀ m, ∀ u ∈ S m, ∀ v ∈ S m, ⁅u, v⁆ ∈ S (m + 1)) {I : LieIdeal ℤ L} {c : ℕ}
    (h : ∀ x ∈ I, c • f x ∈ S 0) (m : ℕ) :
    ∀ x ∈ derivedSeriesOfIdeal ℤ L m I, c ^ 2 ^ m • f x ∈ S m := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    intro x hx
    rw [derivedSeriesOfIdeal_succ, ← LieSubmodule.mem_toSubmodule,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
    induction hx using Submodule.span_induction with
    | zero => rw [map_zero, smul_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [map_add, smul_add]; exact add_mem hy hz
    | smul k y _ hy => rw [map_zsmul, smul_comm]; exact zsmul_mem hy k
    | mem y hy =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hy
      rw [hf, pow_succ, mul_two, pow_add, mul_smul, ← lie_nsmul, ← nsmul_lie]
      exact hS m _ (ih a ha) _ (ih b hb)

variable {L : Type*} [LieRing L]

/-- The term `2 ^ (n - 1) - 1` of the derived series is killed by a power of `n`. -/
private lemma pow_smul_eq_zero {n : ℕ} [NeZero n] {R : Type*} [CommRing R] [IsDomain R]
    [Module.FaithfullyFlat ℤ R] {ψ : AddChar (ZMod n) R} (hψ : ψ.IsPrimitive) (φ : L →ₗ⁅ℤ⁆ L)
    (hφ : φ^[n] = id) (hreg : ∀ x, φ x = x → x = 0) {x : L}
    (hx : x ∈ derivedSeries ℤ L (2 ^ (n - 1) - 1)) : n ^ 2 ^ (2 ^ (n - 1) - 1) • x = 0 := by
  let f : R ⊗[ℤ] L →ₗ⁅R⁆ R ⊗[ℤ] L := LieHom.baseChange ℤ R φ
  let X (a : ZMod n) : AddSubgroup (R ⊗[ℤ] L) :=
    (Module.End.eigenspace (f : R ⊗[ℤ] L →ₗ[R] R ⊗[ℤ] L) (ψ a)).toAddSubgroup
  have mem_X {a : ZMod n} {z : R ⊗[ℤ] L} : z ∈ X a ↔ f z = ψ a • z :=
    Module.End.mem_eigenspace_iff
  have hX : derived X ≤ X := by
    refine fun _ => derived_apply_le fun a b hab z hz w hw => ?_
    rw [mem_X] at hz hw ⊢
    rw [← hab, AddChar.map_add_eq_mul]
    exact map_lie_eq_smul f hz hw
  have h0 : X 0 = ⊥ := by
    refine le_bot_iff.mp fun z hz => ?_
    rw [mem_X, AddChar.map_zero_eq_one, one_smul] at hz
    let δ : L →ₗ[ℤ] L := (φ : L →ₗ[ℤ] L) - LinearMap.id
    have hδ : Function.Injective δ :=
      (injective_iff_map_eq_zero δ).mpr fun x hx => hreg x (sub_eq_zero.mp hx)
    apply Module.Flat.lTensor_preserves_injective_linearMap (M := R) δ hδ
    rw [map_zero, LinearMap.lTensor_sub, LinearMap.sub_apply, LinearMap.lTensor_id_apply,
      sub_eq_zero]
    exact hz
  let g : L →+ R ⊗[ℤ] L := (TensorProduct.mk ℤ R L 1).toAddMonoidHom
  have hg (y z : L) : g ⁅y, z⁆ = ⁅g y, g z⁆ := by
    change (1 : R) ⊗ₜ[ℤ] ⁅y, z⁆ = ⁅(1 : R) ⊗ₜ[ℤ] y, (1 : R) ⊗ₜ[ℤ] z⁆
    rw [ExtendScalars.bracket_tmul, one_mul]
  have hfg (y : L) : f^[n] (g y) = g y := by
    rw [← (show Function.Semiconj g φ f from fun _ => rfl).iterate_right n y, hφ, id]
  have h := pow_smul_map_mem hg (S := fun m => ⨆ a, derived^[m] X a) (fun m u hu v hv => by
      rw [Function.iterate_succ_apply']
      exact lie_mem_iSup_derived hu hv)
    (I := ⊤) (c := n) (fun y _ => by
      obtain ⟨e, he, hsum⟩ := exists_sum_eigenvectors hψ (f : R ⊗[ℤ] L →ₗ[R] R ⊗[ℤ] L) (hfg y)
      rw [← hsum]
      exact sum_mem fun a _ => AddSubgroup.mem_iSup_of_mem a (mem_X.mpr (he a))) _ x hx
  rw [iterate_derived_eq_bot hX h0, ← map_nsmul] at h
  simp only [Pi.bot_apply, iSup_bot, AddSubgroup.mem_bot] at h
  exact (Module.FaithfullyFlat.one_tmul_eq_zero_iff ℤ L (A := R) _).mp h

/-! ### Torsion -/

/-- If `f` fixes only `0` and `p` is a prime, then `f ^ p` fixes no nonzero element of `p`-power
order. -/
private lemma eq_zero_of_pow_prime_apply_eq {A : Type*} [AddCommGroup A] {f : Module.End ℤ A}
    (hf : ∀ x, f x = x → x = 0) {p : ℕ} (hp : p.Prime) (e : ℕ) {x : A} (hx : (f ^ p) x = x)
    (he : p ^ e • x = 0) : x = 0 := by
  induction e generalizing x with
  | zero => simpa using he
  | succ e ih =>
    have hpx : p • x = 0 := ih (by rw [map_nsmul, hx]) (by rwa [smul_smul, ← pow_succ])
    obtain ⟨r, hr⟩ := (Commute.one_right (f - 1)).exists_add_pow_prime_eq hp
    rw [sub_add_cancel, mul_one, one_pow, mul_assoc, ← nsmul_eq_mul] at hr
    have h := LinearMap.congr_fun hr x
    rw [hx, LinearMap.add_apply, LinearMap.add_apply, one_apply_eq_self, LinearMap.smul_apply,
      ← map_nsmul, hpx, map_zero, add_zero] at h
    have hker (m : ℕ) : ((f - 1) ^ m) x = 0 → x = 0 := by
      induction m with
      | zero => exact fun h => h
      | succ m ihm =>
        rw [pow_succ', mul_apply_eq_comp]
        exact fun h => ihm (hf _ (sub_eq_zero.mp h))
    exact hker p (add_eq_right.mp h.symm)

/-- The ideal of elements of `p`-power order. -/
private def primaryIdeal (L : Type*) [LieRing L] (p : ℕ) : LieIdeal ℤ L where
  __ := Submodule.torsion' ℤ L (Submonoid.powers p)
  lie_mem := by
    rintro x y ⟨⟨_, e, rfl⟩, h⟩
    refine ⟨⟨_, e, rfl⟩, ?_⟩
    change p ^ e • y = 0 at h
    change p ^ e • ⁅x, y⁆ = 0
    rw [← lie_nsmul, h, lie_zero]

private lemma mem_primaryIdeal {p : ℕ} {x : L} : x ∈ primaryIdeal L p ↔ ∃ e : ℕ, p ^ e • x = 0 :=
  ⟨fun ⟨⟨_, e, rfl⟩, h⟩ => ⟨e, h⟩, fun ⟨e, h⟩ => ⟨⟨_, e, rfl⟩, h⟩⟩

/-- The `p`th power of an endomorphism, on the elements of `p`-power order. -/
private def restrictPow (φ : L →ₗ⁅ℤ⁆ L) (p : ℕ) : primaryIdeal L p →ₗ⁅ℤ⁆ primaryIdeal L p where
  toFun x := ⟨φ^[p] x, by
    obtain ⟨e, he⟩ := mem_primaryIdeal.mp x.2
    exact mem_primaryIdeal.mpr ⟨e, by rw [← iterate_map_nsmul, he, iterate_map_zero]⟩⟩
  map_add' _ _ := Subtype.ext (iterate_map_add φ p _ _)
  map_smul' _ _ := Subtype.ext (iterate_map_zsmul φ p _ _)
  map_lie' := Subtype.ext
    ((show Function.Semiconj₂ φ (⁅·, ·⁆) (⁅·, ·⁆) from φ.map_lie).iterate p _ _)

private lemma coe_iterate_restrictPow (φ : L →ₗ⁅ℤ⁆ L) (p m : ℕ) (x : primaryIdeal L p) :
    (((restrictPow φ p)^[m] x : primaryIdeal L p) : L) = φ^[p * m] x := by
  rw [Function.iterate_mul]
  exact (show Function.Semiconj Subtype.val (restrictPow φ p) φ^[p] from fun _ => rfl).iterate_right
    m x

/-- The theorem for Lie rings. -/
private lemma derivedSeries_int_eq_bot (n : ℕ) (hn : 0 < n) (L : Type*) [LieRing L]
    (φ : L →ₗ⁅ℤ⁆ L) (hφ : φ^[n] = id) (hreg : ∀ x, φ x = x → x = 0) :
    derivedSeries ℤ L (2 ^ n - 2) = ⊥ := by
  induction n using Nat.strong_induction_on generalizing L with
  | _ n ih =>
  have : NeZero n := ⟨hn.ne'⟩
  have hk : 2 ^ n - 2 = 2 ^ (n - 1) - 1 + (2 ^ (n - 1) - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    omega
  obtain ⟨_, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) n
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ x ∈ derivedSeries ℤ L (2 ^ (n - 1) - 1), n ^ N • x = 0 :=
    ⟨_, fun x => pow_smul_eq_zero (R := 𝓞 (AlgebraicClosure ℚ))
      (AddChar.zmodChar_primitive_of_primitive_root n hζ.toInteger_isPrimitiveRoot) φ hφ hreg⟩
  have hP (p : ℕ) (hp : p.Prime) (hpn : p ∣ n) :
      derivedSeriesOfIdeal ℤ L (2 ^ (n - 1) - 1) (primaryIdeal L p) = ⊥ := by
    obtain ⟨m, rfl⟩ := hpn
    have hm : 0 < m := pos_of_mul_pos_right hn p.zero_le
    have hlt : m < p * m := by nlinarith [hp.two_le]
    have h := ih m hlt hm (primaryIdeal L p) (restrictPow φ p)
      (funext fun x => Subtype.ext (by rw [coe_iterate_restrictPow, hφ]; rfl))
      (fun x hx => Subtype.ext (by
        obtain ⟨e, he⟩ := mem_primaryIdeal.mp x.2
        refine eq_zero_of_pow_prime_apply_eq (f := (φ : L →ₗ[ℤ] L)) hreg hp e ?_ he
        rw [pow_apply_eq_iterate]
        exact congrArg Subtype.val hx))
    rw [LieIdeal.derivedSeries_eq_bot_iff] at h
    refine le_bot_iff.mp ((derivedSeriesOfIdeal_antitone _ ?_).trans h.le)
    have : 2 ^ m ≤ 2 ^ (p * m - 1) := Nat.pow_le_pow_right two_pos (by omega)
    omega
  rw [hk, derivedSeries_def, derivedSeriesOfIdeal_add]
  refine le_bot_iff.mp fun x hx => ?_
  rw [LieSubmodule.mem_bot, ← AddMonoid.addOrderOf_eq_one_iff]
  by_contra hne
  obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd hne
  have hpn : p ∣ n := hp.dvd_of_dvd_pow
    (hpx.trans (addOrderOf_dvd_of_nsmul_eq_zero (hN x (derivedSeriesOfIdeal_le_self _ _ hx))))
  have h := pow_smul_map_mem (f := .id L) (fun _ _ => rfl)
    (S := fun m => (derivedSeriesOfIdeal ℤ L m (primaryIdeal L p)).toSubmodule.toAddSubgroup)
    (fun m u hu v hv => by
      rw [derivedSeriesOfIdeal_succ]
      exact LieSubmodule.lie_mem_lie hu hv)
    (c := ordCompl[p] n ^ N) (fun y hy => mem_primaryIdeal.mpr ⟨n.factorization p * N, by
      rw [AddMonoidHom.id_apply, smul_smul, pow_mul, ← mul_pow, Nat.ordProj_mul_ordCompl_eq_self]
      exact hN y hy⟩) _ x hx
  change _ ∈ derivedSeriesOfIdeal ℤ L _ (primaryIdeal L p) at h
  rw [hP p hp hpn, LieSubmodule.mem_bot, AddMonoidHom.id_apply] at h
  exact Nat.not_dvd_ordCompl hp hn.ne' (hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow
    (hpx.trans (addOrderOf_dvd_of_nsmul_eq_zero h))))

/-- **Kreknin's theorem.** Let `L` be a Lie algebra over a commutative ring `R`, for example a Lie
ring with `R = ℤ`, and let `φ` be an automorphism of `L` with `φ ^ n = 1` for some `n > 0`. If `φ`
is regular, that is, `φ x = x` only for `x = 0`, then the term `2 ^ n - 2` of the derived series of
`L` is zero, so `L` is solvable of derived length at most `2 ^ n - 2`. The additive group of `L` may
have `n`-torsion.

Source: V. A. Kreknin, *Solvability of Lie algebras with a regular automorphism of finite period*,
Dokl. Akad. Nauk SSSR 150 (1963), 467–469; English translation in Soviet Math. Dokl. 4 (1963),
683–685. -/
public theorem derivedSeries_eq_bot_of_regular_automorphism {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] (φ : L ≃ₗ⁅R⁆ L) {n : ℕ} (hn : 0 < n) (hφ : φ^[n] = id)
    (hreg : ∀ x, φ x = x → x = 0) : derivedSeries R L (2 ^ n - 2) = ⊥ := by
  have h := derivedSeries_int_eq_bot n hn L
    { (φ : L →+ L).toIntLinearMap with map_lie' := φ.map_lie _ _ } hφ hreg
  rw [SetLike.ext'_iff] at h ⊢
  rw [LieIdeal.coe_derivedSeries_eq_int, h]
  rfl

end LieAlgebra

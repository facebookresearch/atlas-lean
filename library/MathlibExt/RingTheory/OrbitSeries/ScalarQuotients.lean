/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OrbitSeries.GradedLattices
public import Mathlib.Algebra.GradedMulAction
public import Mathlib.Algebra.Algebra.Tower
import Mathlib.Tactic.Ring

/-!
# First and second coefficient bounds from annihilators

A homogeneous nonzero scalar gives one difference of delayed series. A second scalar regular
modulo the first gives a second difference. In both cases the bound on the scalar quotient
passes to any graded subquotient of a Noetherian module with these annihilators.
-/

@[expose] public noncomputable section

namespace MathlibExt.OrbitSeries

open PowerSeries

variable {k A M : Type*} [Field k] [CommRing A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M]
  {H : ℕ → Submodule k A} {P Q : ℕ → Submodule k M} {n r s : ℕ} {a b : A}

/-- Hypotheses on scalar pieces in a commutative algebra: finite-dimensional pieces containing
one in zero degree, closed under graded multiplication and homogeneous division, with a finite
family of positive-degree algebra generators and a bound on the pole at one. -/
structure ScalarData (H : ℕ → Submodule k A) (n : ℕ) : Prop where
  /-- The constant one has degree zero. -/
  one : 1 ∈ H 0
  /-- Each scalar piece is finite-dimensional over `k`. -/
  fin : ∀ m, FiniteDimensional k (H m)
  /-- Multiplication adds degrees. -/
  mul : ∀ {i j a b}, a ∈ H i → b ∈ H j → a * b ∈ H (i + j)
  /-- A nonzero quotient by a nonzero homogeneous element has the difference degree. -/
  divide : ∀ {i m a b}, a ∈ H i → a ≠ 0 → a * b ∈ H m → b ≠ 0 → i ≤ m ∧ b ∈ H (m - i)
  /-- A finite family of positive-degree homogeneous elements generates the algebra. -/
  generators : ∃ (ι : Type) (_ : Finite ι) (x : ι → A) (w : ι → ℕ),
    Algebra.adjoin k (Set.range x) = ⊤ ∧ (∀ i, 0 < w i) ∧ ∀ i, x i ∈ H (w i)
  /-- The scalar series has pole order at most `n` at one. -/
  bound : PoleBound (hilbert H) n

/-- Multiplication by `a` sends each piece of `P` into the piece of `Q` of degree `r` higher. -/
def Sends (a : A) (r : ℕ) (P Q : ℕ → Submodule k M) : Prop :=
  ∀ m, ∀ v ∈ P m, a • v ∈ Q (r + m)

private def principal (H : ℕ → Submodule k A) (a : A) (r : ℕ) :=
  shiftMap (LinearMap.mulLeft k a) r H

private theorem principal_le (h : ScalarData H n) (ha : a ∈ H r) : principal H a r ≤ H := by
  apply shiftMap_le_iff.mpr
  intro m v hv
  rw [add_comm m r]
  exact h.mul ha hv

private theorem mem_principal (h : ScalarData H n) (ha : a ∈ H r) (ha' : a ≠ 0)
    {m : ℕ} {x : A} (hx : x ∈ H m) : x ∈ principal H a r m ↔ a ∣ x := by
  constructor
  · intro he
    unfold principal shiftMap at he
    split at he
    · obtain ⟨y, _, rfl⟩ := he
      exact ⟨y, rfl⟩
    · rw [Submodule.mem_bot] at he
      rw [he]; exact dvd_zero _
  · rintro ⟨y, rfl⟩
    by_cases hy : y = 0
    · rw [hy, mul_zero]; exact Submodule.zero_mem _
    obtain ⟨hle, hm⟩ := h.divide ha ha' hx hy
    unfold principal shiftMap
    rw [ite_eq_left hle]
    exact ⟨y, hm, rfl⟩

private theorem kill_principal (h : ScalarData H n) (ha : a ∈ H r) (ha' : a ≠ 0)
    (act : SetLike.GradedSMul H P) (kill : Sends a r P Q) (j m : ℕ) :
    ∀ c ∈ principal H a r j, ∀ v ∈ P m, c • v ∈ Q (j + m) := by
  intro c hc v hv
  have hm := principal_le h ha j hc
  obtain ⟨y, rfl⟩ := (mem_principal h ha ha' hm).mp hc
  by_cases hy : y = 0
  · rw [hy, mul_zero, zero_smul]; exact Submodule.zero_mem _
  obtain ⟨hle, hh⟩ := h.divide ha ha' hm hy
  rw [mul_smul, show j + m = r + (j - r + m) by omega]
  exact kill (j - r + m) _ (act.smul_mem hh hv)

private theorem principal_series [IsDomain A] (h : ScalarData H n) (ha' : a ≠ 0) (r : ℕ) :
    hilbert (principal H a r) = X ^ r * hilbert H := by
  let f := LinearMap.mulLeft k a
  have hk : preimagePiece f r H ⊥ = ⊥ := by
    funext m
    apply bot_unique
    intro v hv
    have he : a * v ∈ (⊥ : Submodule k A) := hv.2
    rw [Submodule.mem_bot] at he ⊢
    exact (mul_eq_zero.mp he).resolve_left ha'
  have hz (j : ℕ) : FiniteDimensional k ((⊥ : ℕ → Submodule k A) j) := by
    rw [Pi.bot_apply]; infer_instance
  simpa only [principal, bot_sup_eq, hk, hilbert_bot, sub_zero] using
    hilbert_sup_shiftMap f r h.fin hz

private theorem pair_series (h : ScalarData H n) (ha : a ∈ H r) (ha' : a ≠ 0) (hb : b ∈ H s)
    (reg : ∀ x, a ∣ b * x → a ∣ x) :
    hilbert H - hilbert (principal H a r ⊔ principal H b s) =
      (hilbert H - hilbert (principal H a r)) -
        X ^ s * (hilbert H - hilbert (principal H a r)) := by
  let I := principal H a r
  let f := LinearMap.mulLeft k b
  have hf (m : ℕ) {v : A} (hv : v ∈ H m) : b * v ∈ H (m + s) := by
    rw [add_comm m]; exact h.mul hb hv
  have he : preimagePiece f s H I = I := by
    funext m
    ext v
    constructor
    · rintro ⟨hv, hv'⟩
      exact (mem_principal h ha ha' hv).mpr (reg v ((mem_principal h ha ha' (hf m hv)).mp hv'))
    · intro hv
      have hm := principal_le h ha m hv
      refine ⟨hm, (mem_principal h ha ha' (hf m hm)).mpr ?_⟩
      exact dvd_mul_of_dvd_right ((mem_principal h ha ha' hm).mp hv) _
  have fin (m : ℕ) : FiniteDimensional k (I m) := by
    have := h.fin m
    exact Submodule.finiteDimensional_of_le (principal_le h ha m)
  have eq := hilbert_sup_shiftMap f s h.fin fin
  rw [he] at eq
  rw [← eq, sub_sub_sub_cancel_right]
  rfl

variable [IsNoetherian A M] [IsScalarTower k A M]

private theorem transfer (h : ScalarData H (n + 1)) (ind : iSupIndep P)
    (fin : ∀ j, FiniteDimensional k (P j)) (le : Q ≤ P)
    (act : SetLike.GradedSMul H P) (actQ : SetLike.GradedSMul H Q)
    {I : ℕ → Submodule k A} (hi : I ≤ H)
    (kill : ∀ j m, ∀ c ∈ I j, ∀ v ∈ P m, c • v ∈ Q (j + m))
    {e : ℚ} (jet : PoleJet (hilbert H - hilbert I) (n + 1) 0 e) :
    ∃ c, PoleJet (hilbert P - hilbert Q) (n + 1) 0 c ∧ (e = 0 → c = 0) := by
  obtain ⟨ι, hι, x, w, gen, pos, hx⟩ := h.generators
  refine poleJet_of_annihilator gen pos ind fin le ?_ h.one ?_ h.fin hi ?_ kill jet
  · intro i m v hv
    rw [add_comm m]; exact actQ.smul_mem (hx i) hv
  · intro i m v hv
    rw [add_comm m]; exact h.mul (hx i) hv
  · exact fun _ _ _ ha _ hv => act.smul_mem ha hv

variable [IsDomain A]

/-- Let `A` be a commutative domain over a field `k` and `M` a Noetherian `A`-module with
compatible `k`-action. Suppose `ScalarData H (n + 1)` holds, `Q ≤ P` are families preserved
by graded multiplication by `H`, and `P` is independent with finite-dimensional pieces.
If a nonzero `a ∈ H r` sends every `P m` into `Q (r + m)`, then there exists a second
coefficient `c` with `PoleJet (hilbert P - hilbert Q) (n + 1) 0 c`. -/
theorem ScalarData.torsion (h : ScalarData H (n + 1)) (ind : iSupIndep P)
    (fin : ∀ j, FiniteDimensional k (P j)) (le : Q ≤ P)
    (act : SetLike.GradedSMul H P) (actQ : SetLike.GradedSMul H Q)
    (ha : a ∈ H r) (ha' : a ≠ 0) (kill : Sends a r P Q) :
    ∃ c, PoleJet (hilbert P - hilbert Q) (n + 1) 0 c := by
  obtain ⟨u, v, hj⟩ := h.bound
  have he := hj.sub (hj.delay r)
  rw [sub_self, ← principal_series h ha' r] at he
  obtain ⟨c, hc, _⟩ := transfer h ind fin le act actQ (principal_le h ha)
    (kill_principal h ha ha' act kill) he
  exact ⟨c, hc⟩

/-- In a Noetherian module over a domain with scalar data at exponent `n + 1`, let `Q ≤ P`
be families preserved by graded scalar multiplication with `P` independent and finite-dimensional
in each degree. If two nonzero homogeneous scalars send `P` to `Q` in the corresponding degrees and
the second is regular modulo the first, both coefficients of the series difference vanish
at this exponent. -/
theorem ScalarData.negligible (h : ScalarData H (n + 1)) (ind : iSupIndep P)
    (fin : ∀ j, FiniteDimensional k (P j)) (le : Q ≤ P)
    (act : SetLike.GradedSMul H P) (actQ : SetLike.GradedSMul H Q)
    (ha : a ∈ H r) (ha' : a ≠ 0) (kill : Sends a r P Q)
    (hb : b ∈ H s) (hb' : b ≠ 0) (kill' : Sends b s P Q) (reg : ∀ x, a ∣ b * x → a ∣ x) :
    PoleJet (hilbert P - hilbert Q) (n + 1) 0 0 := by
  obtain ⟨u, v, hj⟩ := h.bound
  have he := hj.sub (hj.delay r)
  rw [sub_self, ← principal_series h ha' r] at he
  have ht := he.sub (he.delay s)
  rw [← pair_series h ha ha' hb reg, sub_self, mul_zero, sub_zero, sub_self] at ht
  obtain ⟨c, hc, heq⟩ := transfer h ind fin le act actQ
    (sup_le (principal_le h ha) (principal_le h hb)) (by
      intro j m t ht v hv
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp ht
      rw [add_smul]
      exact Submodule.add_mem _ (kill_principal h ha ha' act kill j m x hx v hv)
        (kill_principal h hb hb' act kill' j m y hy v hv)) ht
  rwa [heq rfl] at hc

/-- Let `Q ≤ P` and `U ≤ V` be graded pairs in a Noetherian module over a domain, with
`U ≤ Q`, `V ≤ P`, and `P` independent and finite-dimensional in each degree. Suppose a nonzero
homogeneous scalar kills both quotients, and a second nonzero homogeneous scalar, regular
modulo the first, sends
`P` into `V` and `Q` into `U` with the prescribed degree increase. For scalar data at exponent
`n + 1`, the two Hilbert coefficients of `V/U` then also hold for `P/Q`. -/
theorem ScalarData.compare (h : ScalarData H (n + 1)) (ind : iSupIndep P)
    (fin : ∀ j, FiniteDimensional k (P j)) {U V : ℕ → Submodule k M}
    (hqp : Q ≤ P) (huv : U ≤ V) (huq : U ≤ Q) (hvp : V ≤ P)
    (ap : SetLike.GradedSMul H P) (aq : SetLike.GradedSMul H Q)
    (av : SetLike.GradedSMul H V) (au : SetLike.GradedSMul H U)
    (ha : a ∈ H r) (ha' : a ≠ 0) (hpq : Sends a r P Q) (hvu : Sends a r V U)
    (hb : b ∈ H s) (hb' : b ≠ 0) (hpv : Sends b s P V) (hqu : Sends b s Q U)
    (reg : ∀ x, a ∣ b * x → a ∣ x)
    {c e : ℚ} (jet : PoleJet (hilbert V - hilbert U) (n + 1) c e) :
    PoleJet (hilbert P - hilbert Q) (n + 1) c e := by
  have fv (m : ℕ) := Submodule.finiteDimensional_of_le (hvp m)
  have fq (m : ℕ) := Submodule.finiteDimensional_of_le (hqp m)
  have fs (m : ℕ) := Submodule.finiteDimensional_of_le
    (show (V ⊓ Q) m ≤ P m from (inf_le_left.trans hvp : V ⊓ Q ≤ P) m)
  have ai : SetLike.GradedSMul H (V ⊓ Q) :=
    ⟨fun _ _ _ _ hx hv => ⟨av.smul_mem hx hv.1, aq.smul_mem hx hv.2⟩⟩
  have asu : SetLike.GradedSMul H (V ⊔ Q) := by
    constructor
    intro i j x y hx hy
    obtain ⟨v, hv, q, hq, rfl⟩ := Submodule.mem_sup.mp hy
    rw [smul_add]
    exact Submodule.add_mem_sup (av.smul_mem hx hv) (aq.smul_mem hx hq)
  have h₁ := h.negligible ind fin (sup_le hvp hqp) ap asu ha ha'
    (fun m v hv => Submodule.mem_sup_right (hpq m v hv)) hb hb'
    (fun m v hv => Submodule.mem_sup_left (hpv m v hv)) reg
  have h₂ := h.negligible (ind.mono (inf_le_left.trans hvp : V ⊓ Q ≤ P)) fs
    (le_inf huv huq) ai au ha ha' (fun m v hv => hvu m v hv.1)
    hb hb' (fun m v hv => hqu m v hv.2) reg
  have he : hilbert P - hilbert Q = (hilbert V - hilbert U) +
      (hilbert P - hilbert (V ⊔ Q)) - (hilbert (V ⊓ Q) - hilbert U) := by
    rw [show hilbert (V ⊔ Q) = hilbert V + hilbert Q - hilbert (V ⊓ Q) from
      eq_sub_of_add_eq (hilbert_sup_inf fv fq)]
    ring
  rw [he]
  simpa only [add_zero, sub_zero] using (jet.add h₁).sub h₂

end MathlibExt.OrbitSeries

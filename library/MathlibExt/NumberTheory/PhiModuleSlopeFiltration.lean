/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.WittVector.Isocrystal
public import MathlibExt.RingTheory.PhiNModule.Basic
public import MathlibExt.RingTheory.PhiNModule.Isocrystal

/-!
# The slope filtration of a `φ`-module over `K₀`

For a prime `p`, a perfect field `k` of characteristic `p` and a finite-dimensional isocrystal
`V` over `K₀ = K(p, k)`, this module proves
`WantedExt.NumberTheory.PhiModuleSlopeFiltration.phiModule_slopeFiltration`: the subspaces
`V^μ = M_{h,d}[1/p]` (`μ = d/h`) do not depend on the lattice `M` or on the pair `(h, d)`, are
characterized by finite generation of the `W`-module spanned by the `φ_{h,d}`-orbit, are stable
under `φ`, form a decreasing filtration equal to `V` for `μ ≪ 0` and to `0` for `μ ≫ 0`, and are
left exact in short exact sequences of isocrystals.

The proof uses that `W = W(k)` is a discrete valuation ring with uniformizer `p` (hence
Noetherian): a vector lies in `V^μ` exactly when its `φ_{h,d}`-orbit spans a finitely generated
`W`-module, a condition that involves neither `M` nor the choice of `(h, d)`.

## References

* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations* (book draft, 2022),
  §8.2.2, Proposition 8.27 and Lemma 8.28 (1).
-/

@[expose] public section

namespace WantedExt.NumberTheory.PhiModuleSlopeFiltration

open scoped Isocrystal

noncomputable instance wittModule (p : ℕ) [Fact p.Prime] (k V : Type*) [Field k]
    [CharP k p] [PerfectRing k p] [AddCommGroup V] [WittVector.Isocrystal p k V] :
    Module (WittVector p k) V :=
  Module.compHom V (algebraMap (WittVector p k) K(p, k))

noncomputable def phiHD (p : ℕ) [Fact p.Prime] (k V : Type*) [Field k] [CharP k p]
    [PerfectRing k p] [AddCommGroup V] [WittVector.Isocrystal p k V] (h : ℕ) (d : ℤ)
    (x : V) : V :=
  (p : K(p, k)) ^ (-d) • ((Φ(p, k) : V → V)^[h] x)

noncomputable def latHD (p : ℕ) [Fact p.Prime] (k V : Type*) [Field k] [CharP k p]
    [PerfectRing k p] [AddCommGroup V] [WittVector.Isocrystal p k V]
    (M : Submodule (WittVector p k) V) (h : ℕ) (d : ℤ) : Set V :=
  {x | ∀ n : ℕ, ((phiHD p k V h d)^[n] x) ∈ M}

noncomputable def lattice0 (p : ℕ) [Fact p.Prime] (k V : Type*) [Field k] [CharP k p]
    [PerfectRing k p] [AddCommGroup V] [WittVector.Isocrystal p k V]
    [FiniteDimensional K(p, k) V] : Submodule (WittVector p k) V :=
  Submodule.span (WittVector p k) (Set.range (Module.finBasis K(p, k) V))

noncomputable def slopeSubmodule (p : ℕ) [Fact p.Prime] (k V : Type*) [Field k] [CharP k p]
    [PerfectRing k p] [AddCommGroup V] [WittVector.Isocrystal p k V]
    [FiniteDimensional K(p, k) V] (μ : ℚ) : Submodule K(p, k) V :=
  Submodule.span K(p, k) (latHD p k V (lattice0 p k V) μ.den μ.num)

section Helpers

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]

omit [PerfectRing k p] in
variable (p k) in
private theorem p_ne_zero : (p : K(p, k)) ≠ 0 := by
  rw [← map_natCast (algebraMap (WittVector p k) K(p, k))]
  exact (map_ne_zero_iff _ (IsFractionRing.injective (WittVector p k) K(p, k))).2
    (WittVector.irreducible (k := k) p).ne_zero

private theorem frob_algebraMap (w : WittVector p k) :
    ∃ w' : WittVector p k, φ(p, k) (algebraMap (WittVector p k) K(p, k) w) =
      algebraMap (WittVector p k) K(p, k) w' :=
  ⟨_, IsFractionRing.ringEquivOfRingEquiv_algebraMap (WittVector.frobeniusEquiv p k) w⟩

private theorem frob_symm_algebraMap (w : WittVector p k) :
    ∃ w' : WittVector p k,
      (WittVector.FractionRing.frobenius p k).symm (algebraMap (WittVector p k) K(p, k) w) =
        algebraMap (WittVector p k) K(p, k) w' := by
  refine ⟨(WittVector.frobeniusEquiv p k).symm w, ?_⟩
  rw [RingEquiv.symm_apply_eq]
  have h1 : WittVector.FractionRing.frobenius p k
      (algebraMap (WittVector p k) K(p, k) ((WittVector.frobeniusEquiv p k).symm w)) =
        algebraMap (WittVector p k) K(p, k)
          ((WittVector.frobeniusEquiv p k) ((WittVector.frobeniusEquiv p k).symm w)) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _
  rw [RingEquiv.apply_symm_apply] at h1
  exact h1.symm

private theorem frob_iterate_algebraMap (n : ℕ) (w : WittVector p k) :
    ∃ w' : WittVector p k, (φ(p, k) : K(p, k) → K(p, k))^[n]
      (algebraMap (WittVector p k) K(p, k) w) = algebraMap (WittVector p k) K(p, k) w' := by
  induction n with
  | zero => exact ⟨w, rfl⟩
  | succ n ih =>
    obtain ⟨w₁, hw₁⟩ := ih
    obtain ⟨w₂, hw₂⟩ := frob_algebraMap w₁
    exact ⟨w₂, by rw [Function.iterate_succ_apply', hw₁, hw₂]⟩

private theorem frob_p_zpow (j : ℤ) : φ(p, k) ((p : K(p, k)) ^ j) = (p : K(p, k)) ^ j := by
  rw [map_zpow₀, map_natCast]

private theorem frob_p_pow (j : ℕ) : φ(p, k) ((p : K(p, k)) ^ j) = (p : K(p, k)) ^ j := by
  rw [map_pow, map_natCast]

variable {V : Type*} [AddCommGroup V] [WittVector.Isocrystal p k V]

private theorem witt_smul_def (w : WittVector p k) (x : V) :
    w • x = algebraMap (WittVector p k) K(p, k) w • x := rfl

private theorem Phi_smul (c : K(p, k)) (x : V) :
    (Φ(p, k) : V → V) (c • x) = φ(p, k) c • (Φ(p, k) : V → V) x :=
  LinearEquiv.map_smulₛₗ (WittVector.Isocrystal.frobenius p k) c x

private instance isScalarTower_witt : IsScalarTower (WittVector p k) K(p, k) V :=
  ⟨fun w c x => by rw [witt_smul_def, Algebra.smul_def, mul_smul]⟩

private theorem Phi_iterate_smul (n : ℕ) (c : K(p, k)) (x : V) :
    (Φ(p, k) : V → V)^[n] (c • x) =
      (φ(p, k) : K(p, k) → K(p, k))^[n] c • (Φ(p, k) : V → V)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Phi_smul, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

private theorem Phi_iterate_add (n : ℕ) (x y : V) :
    (Φ(p, k) : V → V)^[n] (x + y) = (Φ(p, k) : V → V)^[n] x + (Φ(p, k) : V → V)^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]

private theorem phiHD_iterate (h : ℕ) (d : ℤ) (n : ℕ) (x : V) :
    (phiHD p k V h d)^[n] x = (p : K(p, k)) ^ (-(d * n)) • (Φ(p, k) : V → V)^[h * n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, phiHD, Phi_iterate_smul,
      Function.iterate_fixed (frob_p_zpow _), smul_smul, ← Function.iterate_add_apply,
      ← zpow_add₀ (p_ne_zero p k), show h + h * n = h * (n + 1) by ring,
      show -d + -(d * (n : ℤ)) = -(d * ((n + 1 : ℕ) : ℤ)) by push_cast; ring]

private theorem phiHD_iterate_smul_of_fixed (h : ℕ) (d : ℤ) (n : ℕ) {c : K(p, k)}
    (hc : φ(p, k) c = c) (x : V) :
    (phiHD p k V h d)^[n] (c • x) = c • (phiHD p k V h d)^[n] x := by
  rw [phiHD_iterate, phiHD_iterate, Phi_iterate_smul, Function.iterate_fixed hc, smul_comm]

private theorem phiHD_iterate_witt_smul (h : ℕ) (d : ℤ) (n : ℕ) (w : WittVector p k) (x : V) :
    ∃ w' : WittVector p k, (phiHD p k V h d)^[n] (w • x) = w' • (phiHD p k V h d)^[n] x := by
  obtain ⟨w', hw'⟩ := frob_iterate_algebraMap (h * n) w
  refine ⟨w', ?_⟩
  simp only [witt_smul_def]
  rw [phiHD_iterate, phiHD_iterate, Phi_iterate_smul, hw', smul_comm]

private theorem phiHD_iterate_add (h : ℕ) (d : ℤ) (n : ℕ) (x y : V) :
    (phiHD p k V h d)^[n] (x + y) = (phiHD p k V h d)^[n] x + (phiHD p k V h d)^[n] y := by
  simp only [phiHD_iterate, Phi_iterate_add, smul_add]

private theorem phiHD_iterate_zero (h : ℕ) (d : ℤ) (n : ℕ) :
    (phiHD p k V h d)^[n] 0 = 0 := by
  rw [phiHD_iterate, Function.iterate_fixed (map_zero _), smul_zero]

variable (p k) in
/-- The `W`-module generated by the orbit of `x` under `φ_{h,d}`. -/
private noncomputable def orbit (h : ℕ) (d : ℤ) (x : V) : Submodule (WittVector p k) V :=
  Submodule.span (WittVector p k) {y | ∃ n : ℕ, (phiHD p k V h d)^[n] x = y}

private theorem iter_mem_orbit (h : ℕ) (d : ℤ) (n : ℕ) (x : V) :
    (phiHD p k V h d)^[n] x ∈ orbit p k h d x :=
  Submodule.subset_span ⟨n, rfl⟩

/-- Multiplication by a scalar of `K(p, k)`, as a `W`-linear map. -/
private noncomputable def scale (c : K(p, k)) : V →ₗ[WittVector p k] V where
  toFun x := c • x
  map_add' x y := smul_add c x y
  map_smul' w x := by
    simp only [witt_smul_def, RingHom.id_apply]
    rw [smul_comm]

private theorem orbit_zero_fg (h : ℕ) (d : ℤ) : (orbit p k h d (0 : V)).FG := by
  have : orbit p k h d (0 : V) = ⊥ := by
    refine eq_bot_iff.2 (Submodule.span_le.2 ?_)
    rintro _ ⟨n, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_bot]
    exact phiHD_iterate_zero h d n
  rw [this]
  exact Submodule.fg_bot

private theorem orbit_add_le (h : ℕ) (d : ℤ) (x y : V) :
    orbit p k h d (x + y) ≤ orbit p k h d x ⊔ orbit p k h d y := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨n, rfl⟩
  rw [SetLike.mem_coe, phiHD_iterate_add]
  exact Submodule.add_mem_sup (iter_mem_orbit h d n x) (iter_mem_orbit h d n y)

private theorem orbit_smul_fixed_le (h : ℕ) (d : ℤ) {c : K(p, k)} (hc : φ(p, k) c = c)
    (x : V) : orbit p k h d (c • x) ≤ (orbit p k h d x).map (scale c) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨n, rfl⟩
  rw [SetLike.mem_coe, phiHD_iterate_smul_of_fixed h d n hc]
  exact Submodule.mem_map_of_mem (iter_mem_orbit h d n x)

private theorem orbit_witt_smul_le (h : ℕ) (d : ℤ) (w : WittVector p k) (x : V) :
    orbit p k h d (w • x) ≤ orbit p k h d x := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨n, rfl⟩
  obtain ⟨w', hw'⟩ := phiHD_iterate_witt_smul h d n w x
  rw [SetLike.mem_coe, hw']
  exact Submodule.smul_mem _ w' (iter_mem_orbit h d n x)

private theorem exists_p_pow_mul_eq (c : K(p, k)) :
    ∃ (a : ℕ) (w : WittVector p k),
      (p : K(p, k)) ^ a * c = algebraMap (WittVector p k) K(p, k) w := by
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (WittVector p k) c
  obtain ⟨m, u, rfl⟩ := WittVector.exists_eq_pow_p_mul' y (nonZeroDivisors.ne_zero hy)
  refine ⟨m, x * ↑u⁻¹, ?_⟩
  have hu : algebraMap (WittVector p k) K(p, k) (u : WittVector p k) ≠ 0 :=
    (u.isUnit.map _).ne_zero
  have hpm : (p : K(p, k)) ^ m ≠ 0 := pow_ne_zero _ (p_ne_zero p k)
  rw [map_mul, map_mul, map_pow, map_natCast, map_units_inv]
  field_simp

variable (p k V) in
/-- The `K(p, k)`-subspace of vectors with finitely generated `φ_{h,d}`-orbit. -/
private noncomputable def orbitSub (h : ℕ) (d : ℤ) : Submodule K(p, k) V where
  carrier := {x | (orbit p k h d x).FG}
  add_mem' {x y} hx hy := by
    have hx' : (orbit p k h d x).FG := hx
    have hy' : (orbit p k h d y).FG := hy
    exact (hx'.sup hy').of_le (orbit_add_le h d x y)
  zero_mem' := orbit_zero_fg h d
  smul_mem' c x hx := by
    obtain ⟨a, w, hw⟩ := exists_p_pow_mul_eq c
    have hpa : (p : K(p, k)) ^ a ≠ 0 := pow_ne_zero _ (p_ne_zero p k)
    have hc : c • x = ((p : K(p, k)) ^ a)⁻¹ • (w • x) := by
      rw [witt_smul_def, ← hw, smul_smul, ← mul_assoc, inv_mul_cancel₀ hpa, one_mul]
    change (orbit p k h d (c • x)).FG
    rw [hc]
    have hw' : (orbit p k h d (w • x)).FG := (hx : (orbit p k h d x).FG).of_le
      (orbit_witt_smul_le h d w x)
    exact (hw'.map _).of_le (orbit_smul_fixed_le h d (by rw [map_inv₀, frob_p_pow]) _)

private theorem mem_orbitSub {h : ℕ} {d : ℤ} {x : V} :
    x ∈ orbitSub p k V h d ↔ (orbit p k h d x).FG := Iff.rfl

private theorem p_pow_smul_mem {M : Submodule (WittVector p k) V} {m : ℕ} {v : V}
    (hv : (p : K(p, k)) ^ m • v ∈ M) (j : ℕ) : (p : K(p, k)) ^ (m + j) • v ∈ M := by
  have := M.smul_mem ((p : WittVector p k) ^ j) hv
  rwa [witt_smul_def, map_pow, map_natCast, smul_smul, ← pow_add, add_comm j] at this

private theorem exists_p_pow_smul_mem {M : Submodule (WittVector p k) V}
    (hM : Submodule.span K(p, k) (M : Set V) = ⊤) (v : V) :
    ∃ m : ℕ, (p : K(p, k)) ^ m • v ∈ M := by
  have hv : v ∈ Submodule.span K(p, k) (M : Set V) := by
    rw [hM]
    exact Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem x hx => exact ⟨0, by rwa [pow_zero, one_smul]⟩
  | zero => exact ⟨0, by rw [smul_zero]; exact M.zero_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, ?_⟩
    rw [smul_add]
    refine M.add_mem (p_pow_smul_mem ha b) ?_
    rw [add_comm]
    exact p_pow_smul_mem hb a
  | smul c x _ hx =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, w, hw⟩ := exists_p_pow_mul_eq c
    refine ⟨a + b, ?_⟩
    have := M.smul_mem w ha
    rw [witt_smul_def, ← hw, smul_smul] at this
    convert this using 1
    rw [smul_smul, pow_add]
    congr 1
    ring

private theorem exists_p_pow_smul_le {M : Submodule (WittVector p k) V}
    (hM : Submodule.span K(p, k) (M : Set V) = ⊤) {N : Submodule (WittVector p k) V}
    (hN : N.FG) : ∃ m : ℕ, ∀ v ∈ N, (p : K(p, k)) ^ m • v ∈ M := by
  classical
  obtain ⟨G, rfl⟩ := hN
  choose f hf using exists_p_pow_smul_mem hM
  refine ⟨G.sup f, fun v hv => ?_⟩
  have hle : Submodule.span (WittVector p k) (G : Set V) ≤
      M.comap (scale ((p : K(p, k)) ^ G.sup f)) := by
    refine Submodule.span_le.2 fun g hg => ?_
    have := p_pow_smul_mem (hf g) (G.sup f - f g)
    rw [Nat.add_sub_cancel' (Finset.le_sup (f := f) hg)] at this
    exact this
  exact hle hv

private theorem mem_span_latHD_iff {M : Submodule (WittVector p k) V} (hMfg : M.FG)
    (hM : Submodule.span K(p, k) (M : Set V) = ⊤) (h : ℕ) (d : ℤ) (x : V) :
    x ∈ Submodule.span K(p, k) (latHD p k V M h d) ↔ (orbit p k h d x).FG := by
  constructor
  · intro hx
    have hle : Submodule.span K(p, k) (latHD p k V M h d) ≤ orbitSub p k V h d := by
      refine Submodule.span_le.2 fun y hy => ?_
      change (orbit p k h d y).FG
      exact hMfg.of_le (Submodule.span_le.2 (by rintro _ ⟨n, rfl⟩; exact hy n))
    exact hle hx
  · intro hx
    obtain ⟨m, hm⟩ := exists_p_pow_smul_le hM hx
    have hpm : (p : K(p, k)) ^ m ≠ 0 := pow_ne_zero _ (p_ne_zero p k)
    have hmem : (p : K(p, k)) ^ m • x ∈ latHD p k V M h d := fun n => by
      rw [phiHD_iterate_smul_of_fixed h d n (frob_p_pow m)]
      exact hm _ (iter_mem_orbit h d n x)
    have := Submodule.smul_mem _ ((p : K(p, k)) ^ m)⁻¹ (Submodule.subset_span (R := K(p, k)) hmem)
    rwa [inv_smul_smul₀ hpm] at this

private theorem map_mem_span_image {f : V → V} (hadd : ∀ x y, f (x + y) = f x + f y)
    (h0 : f 0 = 0)
    (hsmul : ∀ (w : WittVector p k) (x : V), ∃ w' : WittVector p k, f (w • x) = w' • f x)
    {G : Set V} {v : V} (hv : v ∈ Submodule.span (WittVector p k) G) :
    f v ∈ Submodule.span (WittVector p k) (f '' G) := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (Set.mem_image_of_mem f hx)
  | zero => rw [h0]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [hadd]; exact Submodule.add_mem _ hx hy
  | smul w x _ hx =>
    obtain ⟨w', hw'⟩ := hsmul w x
    rw [hw']
    exact Submodule.smul_mem _ w' hx

private theorem Phi_witt_smul (w : WittVector p k) (x : V) :
    ∃ w' : WittVector p k, (Φ(p, k) : V → V) (w • x) = w' • (Φ(p, k) : V → V) x := by
  obtain ⟨w', hw'⟩ := frob_algebraMap w
  refine ⟨w', ?_⟩
  simp only [witt_smul_def]
  rw [Phi_smul, hw']

private theorem phiHD_Phi (h : ℕ) (d : ℤ) (y : V) :
    phiHD p k V h d ((Φ(p, k) : V → V) y) = (Φ(p, k) : V → V) (phiHD p k V h d y) := by
  rw [phiHD, phiHD, Function.Commute.iterate_self (Φ(p, k) : V → V) h y,
    Phi_smul, frob_p_zpow]

private theorem phiHD_iterate_Phi (h : ℕ) (d : ℤ) (n : ℕ) (y : V) :
    (phiHD p k V h d)^[n] ((Φ(p, k) : V → V) y) =
      (Φ(p, k) : V → V) ((phiHD p k V h d)^[n] y) :=
  Function.Commute.iterate_left (fun y => phiHD_Phi h d y) n y

private theorem orbit_Phi_fg {h : ℕ} {d : ℤ} {x : V} (hx : (orbit p k h d x).FG) :
    (orbit p k h d ((Φ(p, k) : V → V) x)).FG := by
  obtain ⟨G, hG⟩ := hx
  refine (Submodule.fg_span ((G.finite_toSet).image (Φ(p, k) : V → V))).of_le
    (Submodule.span_le.2 ?_)
  rintro _ ⟨n, rfl⟩
  rw [SetLike.mem_coe, phiHD_iterate_Phi]
  refine map_mem_span_image (fun a b => map_add _ a b) (map_zero _) Phi_witt_smul ?_
  rw [hG]
  exact iter_mem_orbit h d n x

private theorem phiHD_mul_iterate (h : ℕ) (d : ℤ) (n j : ℕ) (y : V) :
    (phiHD p k V (n * h) (n * d))^[j] y = (phiHD p k V h d)^[n * j] y := by
  rw [phiHD_iterate, phiHD_iterate, show n * h * j = h * (n * j) by ring]
  congr 1
  congr 1
  push_cast
  ring

private theorem orbit_fg_iff_mul {h : ℕ} {d : ℤ} {n : ℕ} (hn : 1 ≤ n) (x : V) :
    (orbit p k h d x).FG ↔ (orbit p k (n * h) (n * d) x).FG := by
  constructor
  · intro hx
    refine hx.of_le (Submodule.span_le.2 ?_)
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, phiHD_mul_iterate]
    exact iter_mem_orbit h d (n * j) x
  · intro hx
    have h1 : ∀ m : ℕ, (Φ(p, k) : V → V)^[m] x ∈ orbitSub p k V (n * h) (n * d) := by
      intro m
      induction m with
      | zero => exact mem_orbitSub.2 hx
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        exact mem_orbitSub.2 (orbit_Phi_fg (mem_orbitSub.1 ih))
    have hmem : ∀ r : ℕ, (orbit p k (n * h) (n * d) ((phiHD p k V h d)^[r] x)).FG := by
      intro r
      rw [← mem_orbitSub, phiHD_iterate]
      exact (orbitSub p k V (n * h) (n * d)).smul_mem _ (h1 (h * r))
    refine (Submodule.fg_iSup
      (fun r : Fin n => orbit p k (n * h) (n * d) ((phiHD p k V h d)^[r] x))
      (fun r => hmem r)).of_le (Submodule.span_le.2 ?_)
    rintro _ ⟨i, rfl⟩
    have hi : (phiHD p k V h d)^[i] x =
        (phiHD p k V (n * h) (n * d))^[i / n] ((phiHD p k V h d)^[i % n] x) := by
      rw [phiHD_mul_iterate, ← Function.iterate_add_apply, Nat.div_add_mod]
    rw [SetLike.mem_coe, hi]
    exact Submodule.mem_iSup_of_mem (⟨i % n, Nat.mod_lt _ hn⟩ : Fin n) (iter_mem_orbit _ _ _ _)

private theorem orbit_fg_congr {h h' : ℕ} {d d' : ℤ} (hh : 1 ≤ h) (hh' : 1 ≤ h')
    (hdd : d * h' = d' * h) (x : V) :
    (orbit p k h d x).FG ↔ (orbit p k h' d' x).FG := by
  rw [orbit_fg_iff_mul (h := h) (d := d) (n := h') hh' x,
    orbit_fg_iff_mul (h := h') (d := d') (n := h) hh x, mul_comm h' h,
    show (h' : ℤ) * d = h * d' by linear_combination hdd]

private theorem int_cross_of_div_eq {h : ℕ} {d : ℤ} {μ : ℚ} (hh : 1 ≤ h)
    (hhd : (d : ℚ) / (h : ℚ) = μ) : d * (μ.den : ℤ) = μ.num * (h : ℤ) := by
  have h0 : (h : ℚ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
  have h1 : (μ.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 μ.den_pos.ne'
  rw [← Rat.num_div_den μ, div_eq_div_iff h0 h1] at hhd
  exact_mod_cast hhd

private theorem lattice0_fg [FiniteDimensional K(p, k) V] : (lattice0 p k V).FG :=
  Submodule.fg_span (Set.finite_range _)

private theorem lattice0_span [FiniteDimensional K(p, k) V] :
    Submodule.span K(p, k) (lattice0 p k V : Set V) = ⊤ := by
  rw [lattice0, Submodule.span_span_of_tower, Module.Basis.span_eq]

private theorem mem_slope_iff [FiniteDimensional K(p, k) V] {μ : ℚ} {h : ℕ} {d : ℤ}
    (hh : 1 ≤ h) (hhd : (d : ℚ) / (h : ℚ) = μ) (x : V) :
    x ∈ slopeSubmodule p k V μ ↔ (orbit p k h d x).FG := by
  rw [slopeSubmodule, mem_span_latHD_iff (lattice0_fg (p := p) (k := k) (V := V))
    (lattice0_span (p := p) (k := k) (V := V))]
  exact orbit_fg_congr μ.den_pos hh (int_cross_of_div_eq hh hhd).symm x

private theorem orbit_fg_of_le {h : ℕ} {d d' : ℤ} (hdd : d ≤ d') {x : V}
    (hx : (orbit p k h d' x).FG) : (orbit p k h d x).FG := by
  obtain ⟨e, rfl⟩ := Int.le.dest hdd
  refine hx.of_le (Submodule.span_le.2 ?_)
  rintro _ ⟨n, rfl⟩
  have key : (phiHD p k V h d)^[n] x =
      ((p : WittVector p k) ^ (e * n)) • (phiHD p k V h (d + e))^[n] x := by
    rw [witt_smul_def, phiHD_iterate, phiHD_iterate, smul_smul, map_pow, map_natCast,
      ← zpow_natCast, ← zpow_add₀ (p_ne_zero p k)]
    congr 1
    congr 1
    push_cast
    ring
  rw [SetLike.mem_coe, key]
  exact Submodule.smul_mem _ _ (iter_mem_orbit h (d + e) n x)

private theorem slope_antitone [FiniteDimensional K(p, k) V] {μ μ' : ℚ} (hμ : μ ≤ μ') :
    slopeSubmodule p k V μ' ≤ slopeSubmodule p k V μ := by
  intro x hx
  have hcross : μ.num * (μ'.den : ℤ) ≤ μ'.num * μ.den := by
    have h1 : (μ.num : ℚ) / μ.den ≤ μ'.num / μ'.den := by
      rwa [Rat.num_div_den, Rat.num_div_den]
    rw [div_le_div_iff₀ (by exact_mod_cast μ.den_pos) (by exact_mod_cast μ'.den_pos)] at h1
    exact_mod_cast h1
  rw [mem_slope_iff μ'.den_pos (Rat.num_div_den μ') x,
    orbit_fg_iff_mul (n := μ.den) μ.den_pos, mul_comm μ.den μ'.den] at hx
  rw [mem_slope_iff μ.den_pos (Rat.num_div_den μ) x, orbit_fg_iff_mul (n := μ'.den) μ'.den_pos]
  exact orbit_fg_of_le (by linarith) hx

private theorem exists_orbit_fg_top [FiniteDimensional K(p, k) V] :
    ∃ d₀ : ℤ, ∀ x : V, (orbit p k 1 d₀ x).FG := by
  obtain ⟨a, ha⟩ := exists_p_pow_smul_le (lattice0_span (p := p) (k := k) (V := V))
    (Submodule.fg_span ((Set.finite_range (Module.finBasis K(p, k) V)).image
      (Φ(p, k) : V → V)))
  refine ⟨-(a : ℤ), fun x => ?_⟩
  have hT : ∀ v ∈ lattice0 p k V, phiHD p k V 1 (-(a : ℤ)) v ∈ lattice0 p k V := by
    intro v hv
    have := ha _ (map_mem_span_image (fun a b => map_add _ a b) (map_zero _) Phi_witt_smul hv)
    rw [phiHD, neg_neg, zpow_natCast, Function.iterate_one]
    exact this
  have hTn : ∀ n : ℕ, ∀ v ∈ lattice0 p k V,
      (phiHD p k V 1 (-(a : ℤ)))^[n] v ∈ lattice0 p k V := by
    intro n
    induction n with
    | zero => exact fun v hv => hv
    | succ n ih =>
      intro v hv
      rw [Function.iterate_succ_apply']
      exact hT _ (ih v hv)
  obtain ⟨m, hm⟩ := exists_p_pow_smul_mem (lattice0_span (p := p) (k := k) (V := V)) x
  have h1 : (p : K(p, k)) ^ m • x ∈ orbitSub p k V 1 (-(a : ℤ)) :=
    mem_orbitSub.2 ((lattice0_fg (p := p) (k := k) (V := V)).of_le (Submodule.span_le.2 (by
      rintro _ ⟨n, rfl⟩
      exact hTn n _ hm)))
  have h2 := (orbitSub p k V 1 (-(a : ℤ))).smul_mem ((p : K(p, k)) ^ m)⁻¹ h1
  rwa [inv_smul_smul₀ (pow_ne_zero _ (p_ne_zero p k))] at h2

variable (p k V) in
/-- The inverse of the Frobenius of `V`, as a function. -/
private noncomputable def phiInv : V → V :=
  ⇑(WittVector.Isocrystal.frobenius p k (V := V)).symm

private theorem phiInv_smul (c : K(p, k)) (x : V) :
    phiInv p k V (c • x) = (WittVector.FractionRing.frobenius p k).symm c • phiInv p k V x :=
  LinearEquiv.map_smulₛₗ (WittVector.Isocrystal.frobenius p k (V := V)).symm c x

private theorem phiInv_add (x y : V) :
    phiInv p k V (x + y) = phiInv p k V x + phiInv p k V y := by
  unfold phiInv
  exact map_add _ x y

private theorem phiInv_zero : phiInv p k V 0 = 0 := by
  unfold phiInv
  exact map_zero _

private theorem phiInv_Phi (x : V) : phiInv p k V ((Φ(p, k) : V → V) x) = x := by
  unfold phiInv
  exact LinearEquiv.symm_apply_apply _ x

private theorem phiInv_p_zpow_smul (j : ℤ) (x : V) :
    phiInv p k V ((p : K(p, k)) ^ j • x) = (p : K(p, k)) ^ j • phiInv p k V x := by
  rw [phiInv_smul, map_zpow₀, map_natCast]

private theorem phiInv_witt_smul (w : WittVector p k) (x : V) :
    ∃ w' : WittVector p k, phiInv p k V (w • x) = w' • phiInv p k V x := by
  obtain ⟨w', hw'⟩ := frob_symm_algebraMap w
  refine ⟨w', ?_⟩
  simp only [witt_smul_def]
  rw [phiInv_smul, hw']

private theorem phiInv_iterate_p_zpow_smul (n : ℕ) (j : ℤ) (z : V) :
    (phiInv p k V)^[n] ((p : K(p, k)) ^ j • z) = (p : K(p, k)) ^ j • (phiInv p k V)^[n] z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, phiInv_p_zpow_smul, Function.iterate_succ_apply']

private theorem phiInv_iterate_Phi_iterate (n : ℕ) (z : V) :
    (phiInv p k V)^[n] ((Φ(p, k) : V → V)^[n] z) = z :=
  Function.LeftInverse.iterate (fun y => phiInv_Phi y) n z

private theorem eq_zero_of_forall_mem_lattice0 [FiniteDimensional K(p, k) V] {y : V}
    (hy : ∀ n : ℕ, (p : K(p, k)) ^ (-(n : ℤ)) • y ∈ lattice0 p k V) : y = 0 := by
  have hval : ∀ v ∈ lattice0 p k V, ∀ i,
      0 ≤ WittVector.FractionRing.addValuation p k ((Module.finBasis K(p, k) V).repr v i) := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      intro i
      rw [Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs
      · exact (AddValuation.map_one _).ge
      · rw [AddValuation.map_zero]
        exact le_top
    | zero =>
      intro i
      rw [map_zero, Finsupp.zero_apply, AddValuation.map_zero]
      exact le_top
    | add x z _ _ hx hz =>
      intro i
      rw [map_add, Finsupp.add_apply]
      exact le_trans (le_min (hx i) (hz i)) (AddValuation.map_add _ _ _)
    | smul w x _ hx =>
      intro i
      rw [witt_smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul, AddValuation.map_mul]
      exact add_nonneg (WittVector.FractionRing.addValuation_algebraMap_nonneg p k w) (hx i)
  have hrepr : (Module.finBasis K(p, k) V).repr y = 0 := by
    ext i
    rw [Finsupp.zero_apply, ← AddValuation.top_iff (WittVector.FractionRing.addValuation p k)]
    have hn : ∀ n : ℕ, (0 : WithTop ℤ) ≤ (((-(n : ℤ)) : ℤ) : WithTop ℤ) +
        WittVector.FractionRing.addValuation p k ((Module.finBasis K(p, k) V).repr y i) := by
      intro n
      have := hval _ (hy n) i
      rwa [map_smul, Finsupp.smul_apply, smul_eq_mul, AddValuation.map_mul,
        WittVector.FractionRing.addValuation_p_zpow] at this
    by_contra hne
    obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.1 hne
    have := hn (z.toNat + 1)
    rw [← hz, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe] at this
    omega
  exact (LinearEquiv.map_eq_zero_iff _).1 hrepr

private theorem exists_orbit_fg_bot [FiniteDimensional K(p, k) V] :
    ∃ d₁ : ℤ, ∀ x : V, (orbit p k 1 d₁ x).FG → x = 0 := by
  have hp := p_ne_zero p k
  obtain ⟨c, hc⟩ := exists_p_pow_smul_le (lattice0_span (p := p) (k := k) (V := V))
    (Submodule.fg_span ((Set.finite_range (Module.finBasis K(p, k) V)).image (phiInv p k V)))
  have hΨ : ∀ v ∈ lattice0 p k V, (p : K(p, k)) ^ (c : ℤ) • phiInv p k V v ∈ lattice0 p k V := by
    intro v hv
    rw [zpow_natCast]
    exact hc _ (map_mem_span_image phiInv_add phiInv_zero phiInv_witt_smul hv)
  have hΨn : ∀ n : ℕ, ∀ v ∈ lattice0 p k V,
      (p : K(p, k)) ^ ((c : ℤ) * n) • (phiInv p k V)^[n] v ∈ lattice0 p k V := by
    intro n
    induction n with
    | zero =>
      intro v hv
      simpa using hv
    | succ n ih =>
      intro v hv
      have := hΨ _ (ih v hv)
      rw [phiInv_p_zpow_smul, smul_smul, ← zpow_add₀ hp] at this
      rw [Function.iterate_succ_apply',
        show (c : ℤ) * ((n + 1 : ℕ) : ℤ) = c + c * n by push_cast; ring]
      exact this
  refine ⟨(c : ℤ) + 1, fun x hx => ?_⟩
  obtain ⟨m, hm⟩ := exists_p_pow_smul_le (lattice0_span (p := p) (k := k) (V := V)) hx
  have key : ∀ n : ℕ, (p : K(p, k)) ^ (-(n : ℤ)) • ((p : K(p, k)) ^ m • x) ∈ lattice0 p k V := by
    intro n
    have h1 := hΨn n _ (hm _ (iter_mem_orbit 1 ((c : ℤ) + 1) n x))
    have heq : (p : K(p, k)) ^ ((c : ℤ) * n) • (phiInv p k V)^[n]
        ((p : K(p, k)) ^ m • (phiHD p k V 1 ((c : ℤ) + 1))^[n] x) =
          (p : K(p, k)) ^ (-(n : ℤ)) • ((p : K(p, k)) ^ m • x) := by
      simp only [phiHD_iterate, one_mul, ← zpow_natCast, smul_smul, ← zpow_add₀ hp,
        phiInv_iterate_p_zpow_smul, phiInv_iterate_Phi_iterate]
      congr 1
      congr 1
      ring
    rw [← heq]
    exact h1
  exact (smul_eq_zero.1 (eq_zero_of_forall_mem_lattice0 key)).resolve_left
    (pow_ne_zero _ hp)

/-- A `K(p, k)`-linear map, viewed as a `W`-linear map. -/
private noncomputable def toWitt {D₁ : Type*} [AddCommGroup D₁] [WittVector.Isocrystal p k D₁]
    (f : D₁ →ₗ[K(p, k)] V) : D₁ →ₗ[WittVector p k] V where
  toFun := f
  map_add' := f.map_add
  map_smul' w x := by
    change f (algebraMap (WittVector p k) K(p, k) w • x) =
      algebraMap (WittVector p k) K(p, k) w • f x
    exact f.map_smul _ _

private theorem hom_phiHD_iterate {D₁ : Type*} [AddCommGroup D₁] [WittVector.Isocrystal p k D₁]
    (f : D₁ →ᶠⁱ[p, k] V) (h : ℕ) (d : ℤ) (n : ℕ) (x : D₁) :
    f.toLinearMap ((phiHD p k D₁ h d)^[n] x) = (phiHD p k V h d)^[n] (f.toLinearMap x) := by
  have hc : ∀ m : ℕ, f.toLinearMap ((Φ(p, k) : D₁ → D₁)^[m] x) =
      (Φ(p, k) : V → V)^[m] (f.toLinearMap x) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, f.frob_equivariant]
  rw [phiHD_iterate, phiHD_iterate, map_smul, hc]

private theorem orbit_hom_le {D₁ : Type*} [AddCommGroup D₁] [WittVector.Isocrystal p k D₁]
    (f : D₁ →ᶠⁱ[p, k] V) (h : ℕ) (d : ℤ) (x : D₁) :
    (orbit p k h d x).map (toWitt f.toLinearMap) ≤ orbit p k h d (f.toLinearMap x) := by
  rw [Submodule.map_le_iff_le_comap]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨n, rfl⟩
  change f.toLinearMap ((phiHD p k D₁ h d)^[n] x) ∈ orbit p k h d (f.toLinearMap x)
  rw [hom_phiHD_iterate]
  exact iter_mem_orbit h d n _

private theorem orbit_hom_ge {D₁ : Type*} [AddCommGroup D₁] [WittVector.Isocrystal p k D₁]
    (f : D₁ →ᶠⁱ[p, k] V) (h : ℕ) (d : ℤ) (x : D₁) :
    orbit p k h d (f.toLinearMap x) ≤ (orbit p k h d x).map (toWitt f.toLinearMap) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨n, rfl⟩
  rw [SetLike.mem_coe, ← hom_phiHD_iterate]
  exact Submodule.mem_map_of_mem (iter_mem_orbit h d n x)

end Helpers

set_option linter.unusedVariables false in
/-- **The subspaces `V^μ` of a `φ`-module over `K₀`.** Let `p` be a prime, `k` a perfect field of
characteristic `p`, `W = 𝕎(k)` the ring of `p`-typical Witt vectors and `K₀ = W[1/p]` its fraction
field. Let `V` be a finite-dimensional `φ`-module over `K₀`, formalized as a finite-dimensional
isocrystal (`WittVector.Isocrystal p k V`) with Frobenius `Φ(p, k)`. For `h ≥ 1` and `d ∈ ℤ` put
`φ_{h,d} = p^{-d} φ^h` (`phiHD`); for a `W`-lattice `M ⊂ V` put
`M_{h,d} = ⋂_{n ≥ 0} φ_{h,d}^{-n}(M)` (`latHD`); and for `μ = d/h` put `V^μ = M_{h,d}[1/p]`
(`slopeSubmodule`). Then: (1) `V^μ` depends only on `μ`, not on `M` or on `(h, d)`; (2) `x ∈ V^μ`
if and only if the `W`-module generated by the `φ_{h,d}^n(x)`, `n ≥ 0`, is finitely generated, and
`V^μ` is a `φ`-submodule of `V`; (3) `(V^μ)` is a decreasing filtration, equal to `V` for
`μ ≪ 0` and to `0` for `μ ≫ 0`; (4) for every short exact sequence `0 → D₁ → V → D₂ → 0` of
`φ`-modules and every `μ`, the sequence `0 → D₁^μ → V^μ → D₂^μ` is exact. The filtration `(V^μ)`
is the slope filtration of `V`. A `W`-lattice here is a finitely generated `W`-submodule spanning
`V` over `K₀`; `V^μ` is formed with the reference lattice spanned by `Module.finBasis` and the
canonical pair `(h, d) = (μ.den, μ.num)`, and (1) says every other choice gives the same submodule.
`μ ≪ 0` (resp. `μ ≫ 0`) means: below (resp. above) some bound.

Source: J.-M. Fontaine and Y. Ouyang, _Theory of p-adic Galois Representations_ (book draft,
2022), §8.2.2, Proposition 8.27, p. 201, and Lemma 8.28 (1). -/
public theorem phiModule_slopeFiltration
    (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
    (V : Type*) [AddCommGroup V] [WittVector.Isocrystal p k V]
    [FiniteDimensional K(p, k) V] :
    (∀ (μ : ℚ) (M : Submodule (WittVector p k) V) (hMfg : M.FG)
      (hMspan : Submodule.span K(p, k) (M : Set V) = ⊤)
      (h : ℕ) (d : ℤ) (hh : 1 ≤ h) (hhd : (d : ℚ) / (h : ℚ) = μ),
      Submodule.span K(p, k) (latHD p k V M h d) = slopeSubmodule p k V μ) ∧
    ((∀ (μ : ℚ) (h : ℕ) (d : ℤ) (hh : 1 ≤ h) (hhd : (d : ℚ) / (h : ℚ) = μ) (x : V),
        x ∈ slopeSubmodule p k V μ ↔
          Module.Finite (WittVector p k)
            ↥(Submodule.span (WittVector p k)
              {y | ∃ n : ℕ, (phiHD p k V h d)^[n] x = y})) ∧
      ∀ (μ : ℚ),
        (WittVector.Isocrystal.toPhiNModule p k V).IsStable
          (slopeSubmodule p k V μ)) ∧
    ((∀ (μ μ' : ℚ), μ ≤ μ' →
        slopeSubmodule p k V μ' ≤ slopeSubmodule p k V μ) ∧
      (∃ μ₀ : ℚ, ∀ (μ : ℚ), μ ≤ μ₀ → slopeSubmodule p k V μ = ⊤) ∧
      ∃ μ₁ : ℚ, ∀ (μ : ℚ), μ₁ ≤ μ → slopeSubmodule p k V μ = ⊥) ∧
    ∀ (D₁ D₂ : Type*) [AddCommGroup D₁] [WittVector.Isocrystal p k D₁]
      [FiniteDimensional K(p, k) D₁] [AddCommGroup D₂]
      [WittVector.Isocrystal p k D₂] [FiniteDimensional K(p, k) D₂]
      (f : D₁ →ᶠⁱ[p, k] V) (g : V →ᶠⁱ[p, k] D₂),
      Function.Injective f.toLinearMap → Function.Surjective g.toLinearMap →
        Function.Exact f.toLinearMap g.toLinearMap → ∀ (μ : ℚ),
          (∀ (x : D₁), x ∈ slopeSubmodule p k D₁ μ →
            f.toLinearMap x ∈ slopeSubmodule p k V μ) ∧
          (∀ (y : V), y ∈ slopeSubmodule p k V μ →
            g.toLinearMap y ∈ slopeSubmodule p k D₂ μ) ∧
          (∀ (x : D₁), x ∈ slopeSubmodule p k D₁ μ →
            f.toLinearMap x = 0 → x = 0) ∧
          ∀ (y : V), y ∈ slopeSubmodule p k V μ →
            g.toLinearMap y = 0 →
              ∃ x : D₁, x ∈ slopeSubmodule p k D₁ μ ∧ f.toLinearMap x = y
    := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro μ M hMfg hMspan h d hh hhd
    ext x
    rw [mem_span_latHD_iff hMfg hMspan, mem_slope_iff hh hhd]
  · intro μ h d hh hhd x
    rw [mem_slope_iff hh hhd, Module.Finite.iff_fg]
    rfl
  · intro μ
    refine ⟨fun {x} hx => ?_, fun {x} _ => ?_⟩
    · rw [mem_slope_iff μ.den_pos (Rat.num_div_den μ)] at hx ⊢
      exact orbit_Phi_fg hx
    · change (0 : V →ₗ[K(p, k)] V) x ∈ _
      rw [LinearMap.zero_apply]
      exact Submodule.zero_mem _
  · intro μ μ' hμ
    exact slope_antitone hμ
  · obtain ⟨d₀, hd₀⟩ := exists_orbit_fg_top (p := p) (k := k) (V := V)
    refine ⟨(d₀ : ℚ), fun μ hμ => eq_top_iff.2 fun x _ => slope_antitone hμ ?_⟩
    rw [mem_slope_iff (h := 1) (d := d₀) le_rfl (by simp) x]
    exact hd₀ x
  · obtain ⟨d₁, hd₁⟩ := exists_orbit_fg_bot (p := p) (k := k) (V := V)
    refine ⟨(d₁ : ℚ), fun μ hμ => eq_bot_iff.2 fun x hx => ?_⟩
    have hx' := slope_antitone hμ hx
    rw [mem_slope_iff (h := 1) (d := d₁) le_rfl (by simp) x] at hx'
    exact (Submodule.mem_bot _).2 (hd₁ x hx')
  · intro D₁ D₂ _ _ _ _ _ _ f g hf _ hex μ
    refine ⟨fun x hx => ?_, fun y hy => ?_, fun x _ hfx => hf (hfx.trans (map_zero _).symm),
      fun y hy hgy => ?_⟩
    · rw [mem_slope_iff μ.den_pos (Rat.num_div_den μ)] at hx ⊢
      exact (hx.map _).of_le (orbit_hom_ge f _ _ x)
    · rw [mem_slope_iff μ.den_pos (Rat.num_div_den μ)] at hy ⊢
      exact (hy.map _).of_le (orbit_hom_ge g _ _ y)
    · obtain ⟨x, rfl⟩ := (hex y).1 hgy
      refine ⟨x, ?_, rfl⟩
      rw [mem_slope_iff μ.den_pos (Rat.num_div_den μ)] at hy ⊢
      exact Submodule.fg_of_fg_map_injective (toWitt f.toLinearMap) hf
        (hy.of_le (orbit_hom_le f _ _ x))

end WantedExt.NumberTheory.PhiModuleSlopeFiltration

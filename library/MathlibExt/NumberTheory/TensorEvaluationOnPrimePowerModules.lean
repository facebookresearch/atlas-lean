/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-! # Evaluation of tensor products of two cyclic prime-power modules -/

namespace MetaMathlibExt
open TensorProduct
private def cyc {G : Type*} [AddCommGroup G] (d : ℕ) (x : G) (h : (d : ℤ) • x = 0) :
    ZMod d →+ G :=
  ZMod.lift d ⟨zmultiplesHom G x, h⟩

private lemma cyc_cast {G : Type*} [AddCommGroup G] (d : ℕ) (x : G) (h : (d : ℤ) • x = 0)
    (i : ℤ) : cyc d x h (i : ZMod d) = i • x :=
  ZMod.lift_coe ..

private lemma homCast {G : Type*} [AddCommGroup G] {d : ℕ} (f : ZMod d →+ G) (z : ℤ) :
    f (z : ZMod d) = z • f 1 := by rw [← map_zsmul]; simp

private lemma extOne {G : Type*} [AddCommGroup G] {d : ℕ} {f g : ZMod d →+ G}
    (e : f 1 = g 1) : f = g := by
  ext x; obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x;
  rw [homCast, homCast, e]

private abbrev actMod {N d : ℕ} (hd : d ∣ N) :=
  Module.compHom (ZMod d) (ZMod.castHom hd (ZMod d))

private lemma tensorCyclic (N a b m : ℕ) [Module (ZMod N) (ZMod a)] [Module (ZMod N) (ZMod b)]
    [Module (ZMod N) (ZMod m)] (A : m ∣ a) (B : m ∣ b) (M : m = a ∨ m = b) :
    ∃ e : (ZMod a ⊗[ZMod N] ZMod b) ≃ₗ[ZMod N] ZMod m, e (1 ⊗ₜ 1) = 1 := by
  let R := ZMod N; let u := (ZMod.castHom A (ZMod m)).toAddMonoidHom.toZModLinearMap N;
  let v := (ZMod.castHom B (ZMod m)).toAddMonoidHom.toZModLinearMap N
  let mult (x : ZMod a) : ZMod b →+ ZMod m :=
    (AddMonoidHom.mulLeft (u x)).comp v.toAddMonoidHom
  let h : ZMod a →+ (ZMod b →ₗ[R] ZMod m) :=
    AddMonoidHom.mk' (fun x ↦ (mult x).toZModLinearMap N)
      (by intro x y; ext z; change u (x + y) * v z = _; rw [map_add, add_mul]; rfl)
  let f := TensorProduct.lift (h.toZModLinearMap N);
  let t : ZMod a ⊗[R] ZMod b := (1 : ZMod a) ⊗ₜ[R] (1 : ZMod b)
  have F : f t = 1 := by
    change ZMod.castHom A (ZMod m) 1 * ZMod.castHom B (ZMod m) 1 = 1;
    rw [map_one, map_one, mul_one]
  have T : (m : ℤ) • t = 0 := by
    rcases M with ma | mb
    · rw [ma]; dsimp only [t];
      rw [TensorProduct.smul_tmul', zsmul_eq_mul, mul_one, Int.cast_natCast,
        ZMod.natCast_self, TensorProduct.zero_tmul]
    · rw [mb]; dsimp only [t];
      rw [← TensorProduct.tmul_smul, zsmul_eq_mul, mul_one, Int.cast_natCast,
        ZMod.natCast_self, TensorProduct.tmul_zero]
  let g := (cyc m t T).toZModLinearMap N;
  have G : g 1 = t := by change cyc m t T 1 = t; simpa using cyc_cast m t T 1
  have fg : f.comp g = LinearMap.id := by
    apply LinearMap.toAddMonoidHom_injective;
    apply extOne; change f (g 1) = 1; rw [G, F]
  have gf : g.comp f = LinearMap.id := by
    apply TensorProduct.ext'; intro x y; obtain ⟨i, rfl⟩ := ZMod.intCast_surjective x;
    obtain ⟨j, rfl⟩ := ZMod.intCast_surjective y
    have W : (i : ZMod a) ⊗ₜ[R] (j : ZMod b) = i • (j • t) := by
      rw [smul_comm, smul_tmul', ← tmul_smul]; simp [zsmul_eq_mul]
    change g (f _) = _; rw [W, map_zsmul, map_zsmul, map_zsmul, map_zsmul, F, G]; rfl
  exact
    ⟨LinearEquiv.ofBijective f
        ⟨fun x y E ↦ by
          have H := congrArg g E; change (g.comp f) x = (g.comp f) y at H;
          simpa [gf] using H, fun x ↦ ⟨g x, congrArg (fun l : ZMod m →ₗ[R] ZMod m ↦ l x) fg⟩⟩,
      F⟩

private lemma dualCyclic (N d s : ℕ) [Module (ZMod N) (ZMod d)] (D : 0 < d) (S : 0 < s)
    (E : N = d * s) : ∃ e : ZMod d ≃ₗ[ZMod N] (ZMod d →ₗ[ZMod N] ZMod N), (e 1) 1 = s := by
  let R := ZMod N
  have z : (d : ℤ) • (s : R) = 0 := by
    rw [zsmul_eq_mul, Int.cast_natCast, ← Nat.cast_mul, ← E, ZMod.natCast_self]
  let u := (cyc d (s : R) z).toZModLinearMap N;
  have U : u 1 = s := by simpa [u] using cyc_cast d (s : R) z 1
  have w : (d : ℤ) • u = 0 := by
    ext x; obtain ⟨i, rfl⟩ := ZMod.intCast_surjective x;
    change (d : ℤ) • cyc d (s : R) z (i : ZMod d) = 0; rw [cyc_cast, smul_comm, z, smul_zero]
  let f := (cyc d u w).toZModLinearMap N;
  have F : f 1 = u := by simpa [f] using cyc_cast d u w 1
  have val (j : ℤ) : (f (j : ZMod d)) 1 = (j : R) * s := by
    change cyc d u w (j : ZMod d) 1 = _; rw [cyc_cast]; change j • u 1 = _;
    rw [U, zsmul_eq_mul]
  have inj : Function.Injective f := by
    intro x y h; obtain ⟨i, rfl⟩ := ZMod.intCast_surjective x;
    obtain ⟨j, rfl⟩ := ZMod.intCast_surjective y
    have eq := congrArg (fun u : ZMod d →ₗ[R] R ↦ u 1) h; rw [val, val] at eq
    have modEq :=
      (ZMod.intCast_eq_intCast_iff ((s : ℤ) * i) ((s : ℤ) * j) N).mp
        (by push_cast; simpa only [mul_comm (s : R)] using eq)
    rw [E, Nat.cast_mul, mul_comm (d : ℤ)] at modEq;
    exact
      (ZMod.intCast_eq_intCast_iff ..).mpr (modEq.mul_left_cancel' (by exact_mod_cast S.ne'))
  have onto : Function.Surjective f := by
    intro L; obtain ⟨j, J⟩ := ZMod.intCast_surjective (L 1)
    have h0 : ((d : ℤ) * j : R) = 0 := by
      rw [Int.cast_natCast, J, ← nsmul_eq_mul, ← map_nsmul L]; simp [nsmul_eq_mul]
    have h :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd ((d : ℤ) * j) N).mp
        (by push_cast; simpa only [Int.cast_natCast] using h0)
    rw [E, Nat.cast_mul] at h; obtain ⟨c, C⟩ := h
    have eq : j = (s : ℤ) * c := by
      apply mul_left_cancel₀ (by exact_mod_cast D.ne' : (d : ℤ) ≠ 0); linear_combination C
    refine ⟨(c : ZMod d), ?_⟩; apply LinearMap.toAddMonoidHom_injective; apply extOne;
    change f _ 1 = L 1; rw [val, ← J, eq, Int.cast_mul, Int.cast_natCast, mul_comm]
  exact ⟨LinearEquiv.ofBijective f ⟨inj, onto⟩, F ▸ U⟩

private lemma mulSize (p m e : ℕ) (P : p.Prime) :
    let f : ZMod (p ^ m) →+ ZMod (p ^ m) := AddMonoidHom.mulLeft (p ^ e : ZMod (p ^ m))
    Nat.card f.ker = p ^ (min m e) ∧ Nat.card f.range = p ^ (m - e) := by
  let pr : NeZero p := ⟨P.ne_zero⟩; intro f
  have top : AddSubgroup.zmultiples (1 : ZMod (p ^ m)) = ⊤ := by
    apply top_unique; intro x _;
    obtain ⟨i, rfl⟩ := ZMod.intCast_surjective x; exact ⟨i, by simp⟩
  have eq := f.map_zmultiples (1 : ZMod (p ^ m)); rw [top, ← f.range_eq_map] at eq
  have G : Nat.card f.range = p ^ (m - e) := by
    rw [eq, Nat.card_zmultiples]; change addOrderOf ((p : ZMod (p ^ m)) ^ e * 1) = _;
    rw [mul_one, ← Nat.cast_pow, ZMod.addOrderOf_coe _ (pow_ne_zero _ P.ne_zero)]
    rcases le_total m e with h | h
    · rw [Nat.gcd_eq_left (pow_dvd_pow p h), Nat.div_self (pow_pos P.pos _),
        Nat.sub_eq_zero_of_le h, pow_zero]
    · rw [Nat.gcd_eq_right (pow_dvd_pow p h), Nat.pow_div h P.pos]
  have E := AddSubgroup.card_ker_mul_card_range f; rw [G, Nat.card_zmod] at E
  refine ⟨Nat.eq_of_mul_eq_mul_right (pow_pos P.pos (m - e)) (E.trans ?_), G⟩; rw [← pow_add];
  congr 1; omega

private lemma composeDefect (p n a b : ℕ) (P : p.Prime) (A : a ≤ n) (B : b ≤ n)
    [Module (ZMod (p ^ n)) (ZMod (p ^ a))] [Module (ZMod (p ^ n)) (ZMod (p ^ b))]
    [Module (ZMod (p ^ n)) (ZMod (p ^ (min a b)))] :
    let R := ZMod (p ^ n);
    let X := ZMod (p ^ a);
    let Y := ZMod (p ^ b);
    let M := ZMod (p ^ (min a b))
    let D := (X →ₗ[R] R) →ₗ[R] (Y →ₗ[R] R) →ₗ[R] R
    ∃ (F : X ⊗[R] Y →ₗ[R] D) (U : X ⊗[R] Y ≃ₗ[R] M) (V : M ≃ₗ[R] D),
      (∀ x y h g, F (x ⊗ₜ[R] y) h g = h x * g y) ∧
        U (1 ⊗ₜ[R] 1) = 1 ∧
          (∀ z, F z = V ((p : M) ^ (n - max a b) * U z)) ∧
            Nat.card (LinearMap.ker F) = p ^ (min (min a b) (n - max a b)) ∧
              Nat.card (LinearMap.range F) = p ^ (a + b - n) := by
  intro R X Y M D; let m := min a b; let k := n - max a b
  have pw (i : ℕ) (h : i ≤ n) : p ^ n = p ^ i * p ^ (n - i) := by
    rw [← pow_add]; congr 1;
    omega
  have pp (i) : 0 < p ^ i := pow_pos P.pos i
  obtain ⟨u, U⟩ :=
    tensorCyclic (p ^ n) (p ^ a) (p ^ b) (p ^ m) (pow_dvd_pow _ (min_le_left ..))
      (pow_dvd_pow _ (min_le_right ..)) (by rcases min_choice a b with l | l <;> simp [m, l])
  obtain ⟨da, Da⟩ := dualCyclic _ _ _ (pp a) (pp (n - a)) (pw _ A)
  obtain ⟨db, Db⟩ := dualCyclic _ _ _ (pp b) (pp (n - b)) (pw _ B)
  obtain ⟨dm, Dm⟩ := dualCyclic _ _ _ (pp m) (pp (n - m)) (pw _ (le_trans (min_le_left ..) A))
  let w := (TensorProduct.congr da.symm db.symm).trans u
  let v : M ≃ₗ[R] D :=
    (dm.trans (LinearEquiv.congrLeft R R w.symm)).trans
      (TensorProduct.lift.equiv (RingHom.id R) _ _ R).symm
  let c := (p : M) ^ k; let l := (AddMonoidHom.mulLeft c).toZModLinearMap (p ^ n);
  let f := v.toLinearMap.comp (l.comp u.toLinearMap)
  have V (j : ℤ) : v (j : M) (da 1) (db 1) = j • (p ^ (n - m) : ℕ) • (1 : R) := by
    change dm (j : M) (w (da 1 ⊗ₜ[R] db 1)) = _;
    have W : w (da 1 ⊗ₜ[R] db 1) = 1 := by
      change u ((TensorProduct.congr da.symm db.symm) _) = 1;
      rw [TensorProduct.congr_tmul, da.symm_apply_apply, db.symm_apply_apply, U]
    rw [W, show (j : M) = j • (1 : M) by simp, map_zsmul]; change j • (dm 1 1) = _; rw [Dm];
    simp
  have gen : f ((1 : X) ⊗ₜ[R] (1 : Y)) (da 1) (db 1) = (da 1) 1 * (db 1) 1 := by
    change v (c * u _) _ _ = _; rw [U, mul_one];
    have cast : c = (((p ^ k : ℕ) : ℤ) : M) := by dsimp [c]; push_cast; rfl
    rw [cast, V, Da, Db];
    simp only [nsmul_eq_mul, zsmul_eq_mul, Int.cast_pow, Int.cast_natCast, Nat.cast_pow,
      mul_one];
    rw [← pow_add, ← pow_add]; congr 1; dsimp [m, k]; omega
  refine ⟨f, u, v, ?_, U, fun _ ↦ rfl, ?_, ?_⟩
  · intro x y h g; obtain ⟨x', rfl⟩ := ZMod.intCast_surjective x;
    obtain ⟨y', rfl⟩ := ZMod.intCast_surjective y
    obtain ⟨a', rfl⟩ := da.surjective h; obtain ⟨b', rfl⟩ := db.surjective g;
    obtain ⟨i, rfl⟩ := ZMod.intCast_surjective a';
    obtain ⟨j, rfl⟩ := ZMod.intCast_surjective b'
    have dsm (r : ℤ) (l : D) (h : X →ₗ[R] R) (g : Y →ₗ[R] R) : (r • l) h g = r • l h g := rfl
    have xs (h : X →ₗ[R] R) : (i • h) (x' : X) = i • (x' • h 1) :=
      congrArg (i • ·) (homCast h.toAddMonoidHom x')
    have ys (g : Y →ₗ[R] R) : (j • g) (y' : Y) = j • (y' • g 1) :=
      congrArg (j • ·) (homCast g.toAddMonoidHom y')
    have L : (x' : X) ⊗ₜ[R] (y' : Y) = x' • (y' • ((1 : X) ⊗ₜ[R] (1 : Y))) := by
      rw [smul_comm, smul_tmul', ← tmul_smul]; simp
    rw [L, map_zsmul, map_zsmul,
      show da (i : X) = i • da 1 from homCast da.toLinearMap.toAddMonoidHom i,
      show db (j : Y) = j • db 1 from homCast db.toLinearMap.toAddMonoidHom j, dsm, dsm, xs,
      ys]
    let l0 := f ((1 : X) ⊗ₜ[R] (1 : Y));
    have eval (h : X →ₗ[R] R) (g : Y →ₗ[R] R) : l0 (i • h) (j • g) = i • (j • l0 h g) := by
      rw [map_zsmul l0]; change i • (l0 h (j • g)) = _; rw [map_zsmul]
    rw [eval, gen]; simp only [zsmul_eq_mul]; ring
  · let e : LinearMap.ker f ≃ (AddMonoidHom.mulLeft c).ker :=
      Equiv.subtypeEquiv u.toEquiv
        (fun x ↦ by change v (c * u x) = 0 ↔ c * u x = 0; exact v.map_eq_zero_iff)
    exact (Nat.card_congr e).trans (mulSize p m k P).1
  · let e : (AddMonoidHom.mulLeft c).range ≃ LinearMap.range f :=
      Equiv.subtypeEquiv v.toEquiv
        (fun z ↦ by
          constructor
          · rintro ⟨j, rfl⟩;
            exact ⟨u.symm j, by change v (c * u (u.symm j)) = _; rw [u.apply_symm_apply]; rfl⟩
          · rintro ⟨t, T⟩; exact ⟨u t, v.injective T⟩)
    rw [← Nat.card_congr e, (mulSize p m k P).2]; congr 1; dsimp [m, k]; omega

/-- **The defect of tensor evaluation on cyclic prime-power modules.**
Over $R=ℤ/p^n$, take the two residue modules of lengths $a$ and $b$, with $1≤a,b≤n$.
Write $m=\min(a,b)$ and $M=\max(a,b)$. Both their tensor product and the space of
bilinear forms on their duals are cyclic of length $m$. In cyclic coordinates the natural
evaluation is multiplication by $p^{n-M}$. Its kernel has $p^{\min(m,n-M)}$ elements and
its image has $p^{\max(0,a+b-n)}$ elements. It vanishes exactly when $a+b≤n$ and is an
isomorphism exactly when one input has full length.

Source: K. Conrad, [*Tensor Products*](https://kconrad.math.uconn.edu/blurbs/linmultialg/tensorprod.pdf),
Example 5.12, p. 32, for the zero map when $n=2$ and $a=b=1$. The general formula and both
criteria are derived here. -/
public theorem the_defect_of_tensor_evaluation_on_cyclic_prime_power_modules (p n a b : ℕ)
    (P : p.Prime) (ha : 0 < a) (hb : 0 < b) (A : a ≤ n) (B : b ≤ n) :
    let R := ZMod (p ^ n);
    let X := ZMod (p ^ a);
    let Y := ZMod (p ^ b);
    let m := min a b;
    let M := ZMod (p ^ m)
    let _ : Module R X := Module.compHom X (ZMod.castHom (pow_dvd_pow p A) X)
    let _ : Module R Y := Module.compHom Y (ZMod.castHom (pow_dvd_pow p B) Y)
    let _ : Module R M :=
      Module.compHom M (ZMod.castHom (pow_dvd_pow p ((min_le_left a b).trans A)) M)
    let D := (X →ₗ[R] R) →ₗ[R] (Y →ₗ[R] R) →ₗ[R] R
    ∃ (E : X ⊗[R] Y →ₗ[R] D) (U : X ⊗[R] Y ≃ₗ[R] M) (V : M ≃ₗ[R] D),
      (∀ x y f g, E (x ⊗ₜ[R] y) f g = f x * g y) ∧
        U (1 ⊗ₜ[R] 1) = 1 ∧
          (∀ z, E z = V ((p : M) ^ (n - max a b) * U z)) ∧
            Nat.card (LinearMap.ker E) = p ^ (min m (n - max a b)) ∧
              Nat.card (LinearMap.range E) = p ^ (a + b - n) ∧
                (E = 0 ↔ a + b ≤ n) ∧ (Function.Bijective E ↔ max a b = n) := by
  intro R X Y m M mx my mm D
  obtain ⟨E, U, V, pure, one, C, K, L⟩ := composeDefect p n a b P A B
  refine ⟨E, U, V, pure, one, C, K, L, ?_, ?_⟩
  · have Z : (p : M) ^ (n - max a b) = 0 ↔ a + b ≤ n := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff];
      rw [Nat.pow_dvd_pow_iff_le_right P.one_lt]; dsimp [m]; omega
    constructor
    · intro H; apply Z.mp; have h := C ((1 : X) ⊗ₜ[R] (1 : Y));
      rw [H, LinearMap.zero_apply, one, mul_one] at h; exact V.map_eq_zero_iff.mp h.symm
    · intro H; apply LinearMap.ext; intro x;
      rw [C, (Z.mpr H), zero_mul, map_zero, LinearMap.zero_apply]
  · constructor
    · intro H
      have uniq : Subsingleton (LinearMap.ker E) :=
        ⟨fun x y ↦
          Subtype.ext
            (H.1
              ((show E x.val = 0 from x.property).trans
                (show E y.val = 0 from y.property).symm))⟩
      have eq : (1 : ℕ) = p ^ (min m (n - max a b)) := Nat.card_unique.symm.trans K
      have small : min m (n - max a b) = 0 := by
        by_contra! q;
        have := Nat.one_lt_pow (by omega : min m (n - max a b) ≠ 0) P.one_lt; omega
      dsimp [m] at small; omega
    · intro H;
      have eq : (E : _ → _) = (fun x ↦ V (U x)) := by
        funext x;
        rw [C, H, Nat.sub_self, pow_zero, one_mul]
      rw [eq]; exact V.bijective.comp U.bijective

end MetaMathlibExt

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CrystallinePrismaticComparison.Internal.FramedPoints
public import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Derivations of the ring of a universal framed point

Let `p` be prime and let `q` be a universal framed point of `(R, z)` in `A`, with decidable
equality on the index set. The commuting derivations `D · s` of `A` satisfy `D (b t) s = δ_{st}`
and `D (φ x) s = p * (b s ^ (p - 1) * φ (D x s))` (`D_φ`).
-/

@[expose] public noncomputable section

namespace MathlibExt.CrystallineComparison.Internal

open FrobRing Finset

variable {p : ℕ} [hp : Fact p.Prime]

namespace FrobRing

section Dual

variable {A : FrobRing p} {S : Type} (w : S → A)

/-- In the trivial square-zero extension of a `FrobRing p` by functions into it, divisibility by `p
^ n` is equivalent to divisibility in the base and in each function coordinate. -/
theorem trivSqZeroExt_dvd {x : TrivSqZeroExt A (S → A)} (n : ℕ) :
    (p : TrivSqZeroExt A (S → A)) ^ n ∣ x ↔ (p : A) ^ n ∣ x.fst ∧ ∀ s, (p : A) ^ n ∣ x.snd s := by
  have h (y : TrivSqZeroExt A (S → A)) : (p : TrivSqZeroExt A (S → A)) ^ n * y =
      TrivSqZeroExt.inl ((p : A) ^ n * y.fst) +
        TrivSqZeroExt.inr (fun s => (p : A) ^ n * y.snd s) := by
    have h1 : (p : TrivSqZeroExt A (S → A)) ^ n = TrivSqZeroExt.inl ((p : A) ^ n) := by
      rw [← TrivSqZeroExt.inl_natCast, TrivSqZeroExt.inl_pow]
    rw [h1]
    refine TrivSqZeroExt.ext ?_ (funext fun s => ?_)
    · simp
    · simp
  constructor
  · rintro ⟨y, rfl⟩
    rw [h]
    exact ⟨by simp, fun s => by simp⟩
  · rintro ⟨⟨a, ha⟩, hs⟩
    choose m hm using hs
    refine ⟨TrivSqZeroExt.inl a + TrivSqZeroExt.inr m, ?_⟩
    rw [h]
    refine TrivSqZeroExt.ext ?_ (funext fun s => ?_)
    · simpa using ha
    · simpa using hm s

/-- The square-zero extension of `A` by functions on `S`, with Frobenius lift sending a square-zero
component `m s` to `p * (w s * A.φ (m s))`. -/
def dual : FrobRing p where
  carrier := TrivSqZeroExt A (S → A)
  φ :=
    { toFun := fun x => TrivSqZeroExt.inl (A.φ x.fst) +
        TrivSqZeroExt.inr (fun s => (p : A) * (w s * A.φ (x.snd s)))
      map_one' := by
        refine TrivSqZeroExt.ext (by simp) (funext fun s => by simp)
      map_zero' := by
        refine TrivSqZeroExt.ext (by simp) (funext fun s => by simp)
      map_add' := fun x y => by
        refine TrivSqZeroExt.ext (by simp) (funext fun s => ?_)
        simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
          Pi.add_apply, Pi.zero_apply, map_add]
        ring
      map_mul' := fun x y => by
        refine TrivSqZeroExt.ext (by simp) (funext fun s => ?_)
        simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
          TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.fst_inr, Pi.add_apply, Pi.zero_apply, Pi.smul_apply, map_add, map_mul,
          smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
        ring
      commutes' := fun r => by
        refine TrivSqZeroExt.ext ?_ (funext fun s => ?_)
        · change A.φ (algebraMap ℤ_[p] A r) + 0 = algebraMap ℤ_[p] A r
          rw [add_zero]
          exact A.φ.commutes r
        · change (0 : A) + p * (w s * A.φ 0) = 0
          rw [map_zero, mul_zero, mul_zero, add_zero] }
  φ_sub_pow x := by
    have h := trivSqZeroExt_dvd (p := p) (A := A) (S := S) 1 (x := (TrivSqZeroExt.inl (A.φ x.fst) +
        TrivSqZeroExt.inr (fun s => (p : A) * (w s * A.φ (x.snd s)))) - x ^ p)
    rw [pow_one, pow_one] at h
    refine h.mpr ⟨by simpa using A.φ_sub_pow x.fst, fun s => ?_⟩
    simp only [TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.snd_inr, zero_add, Pi.sub_apply, TrivSqZeroExt.snd_pow, nsmul_eq_mul]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
  torsionFree x hx := by
    have h1 : (p : TrivSqZeroExt A (S → A)) = TrivSqZeroExt.inl (p : A) :=
      (TrivSqZeroExt.inl_natCast _).symm
    rw [h1] at hx
    refine TrivSqZeroExt.ext (A.torsionFree _ ?_) (funext fun s => A.torsionFree _ ?_)
    · simpa using congrArg TrivSqZeroExt.fst hx
    · simpa using congrFun (congrArg TrivSqZeroExt.snd hx) s
  complete := by
    refine isAdicComplete_of (fun x hx => ?_) fun f hf => ?_
    · refine TrivSqZeroExt.ext (A.eq_zero_of_dvd fun n => ((trivSqZeroExt_dvd n).mp (hx n)).1)
        (funext fun s => A.eq_zero_of_dvd fun n => ((trivSqZeroExt_dvd n).mp (hx n)).2 s)
    · obtain ⟨a, ha⟩ := A.exists_limit (fun n => (f n).fst) fun n => by
        simpa using ((trivSqZeroExt_dvd n).mp (hf n)).1
      choose m hm using fun s => A.exists_limit (fun n => (f n).snd s) fun n => by
        simpa using ((trivSqZeroExt_dvd n).mp (hf n)).2 s
      refine ⟨TrivSqZeroExt.inl a + TrivSqZeroExt.inr m, fun n => (trivSqZeroExt_dvd n).mpr
        ⟨by simpa using ha n, fun s => by simpa using hm s n⟩⟩

/-- Elements of the square-zero extension. -/
def dualMk (a : A) (m : S → A) : dual w :=
  (TrivSqZeroExt.inl a + TrivSqZeroExt.inr m : TrivSqZeroExt A (S → A))

/-- The first component. -/
def dualFst (x : dual w) : A := TrivSqZeroExt.fst (show TrivSqZeroExt A (S → A) from x)

/-- The second component. -/
def dualSnd (x : dual w) : S → A := TrivSqZeroExt.snd (show TrivSqZeroExt A (S → A) from x)

variable {w}

/-- Two elements of `dual w` agree if their first components agree and their second components agree
pointwise. -/
theorem dual_ext {x y : dual w} (h1 : dualFst w x = dualFst w y)
    (h2 : ∀ s, dualSnd w x s = dualSnd w y s) : x = y := TrivSqZeroExt.ext h1 (funext h2)

/-- The first component of `dualMk w a m` is `a`. -/
@[simp] theorem dualFst_mk (a : A) (m : S → A) : dualFst w (dualMk w a m) = a := by
  simp [dualFst, dualMk]

/-- The second component of `dualMk w a m` is `m`. -/
@[simp] theorem dualSnd_mk (a : A) (m : S → A) : dualSnd w (dualMk w a m) = m := by
  simp [dualSnd, dualMk]

@[simp] private theorem dualFst_add (x y : dual w) :
    dualFst w (x + y) = dualFst w x + dualFst w y := rfl

@[simp] private theorem dualSnd_add (x y : dual w) (s : S) :
    dualSnd w (x + y) s = dualSnd w x s + dualSnd w y s := rfl

@[simp] private theorem dualFst_mul (x y : dual w) :
    dualFst w (x * y) = dualFst w x * dualFst w y := rfl

/-- The second component in each direction of a product in `dual w` satisfies the product rule with
respect to the first projection. -/
@[simp] theorem dualSnd_mul (x y : dual w) (s : S) :
    dualSnd w (x * y) s = dualFst w x * dualSnd w y s + dualFst w y * dualSnd w x s := by
  change dualFst w x * dualSnd w y s + dualSnd w x s * dualFst w y = _
  rw [mul_comm (dualSnd w x s)]

/-- The first projection from `dual w` commutes with Frobenius. -/
@[simp] theorem dualFst_φ (x : dual w) : dualFst w ((dual w).φ x) = A.φ (dualFst w x) := by
  exact add_zero _

/-- On the second component in direction `s`, Frobenius in `dual w` applies the base Frobenius and
multiplies by `p * w s`. -/
@[simp] theorem dualSnd_φ (x : dual w) (s : S) :
    dualSnd w ((dual w).φ x) s = p * (w s * A.φ (dualSnd w x s)) := by
  exact zero_add _

/-- The first projection from `dual w` preserves `p`-adic scalars. -/
theorem dualFst_algebraMap (r : ℤ_[p]) :
    dualFst w (algebraMap ℤ_[p] (dual w) r) = algebraMap ℤ_[p] A r := rfl

/-- Each second coordinate of a `p`-adic scalar in `dual w` vanishes. -/
theorem dualSnd_algebraMap (r : ℤ_[p]) (s : S) :
    dualSnd w (algebraMap ℤ_[p] (dual w) r) s = 0 :=
  rfl

/-- An element of `dual w` is divisible by `p` exactly when its first component and all its second
coordinates are divisible by `p`. -/
theorem dual_dvd (x : dual w) :
    (p : dual w) ∣ x ↔ (p : A) ∣ dualFst w x ∧ ∀ s, (p : A) ∣ dualSnd w x s := by
  have h := trivSqZeroExt_dvd (p := p) (A := A) (S := S) 1 (x := x)
  rw [pow_one, pow_one] at h
  exact h

variable (w)

/-- The projection onto `A`. -/
def dualFstHom : Hom (dual w) A where
  toAlg :=
    { toFun := dualFst w
      map_one' := rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  comm x := (dualFst_φ x).symm

@[simp] private theorem dualFstHom_apply (x : dual w) : dualFstHom w x = dualFst w x := rfl

/-- The inclusion of `A`. -/
def dualInl : Hom A (dual w) where
  toAlg :=
    { toFun := fun a => dualMk w a 0
      map_one' := dual_ext (by rw [dualFst_mk]; rfl) fun s => by rw [dualSnd_mk]; rfl
      map_zero' := dual_ext (by rw [dualFst_mk]; rfl) fun s => by rw [dualSnd_mk]; rfl
      map_add' := fun x y => dual_ext (by simp) fun s => by simp
      map_mul' := fun x y => dual_ext (by simp) fun s => by simp
      commutes' := fun r => dual_ext (by simp [dualFst_algebraMap])
        fun s => by simp [dualSnd_algebraMap] }
  comm x := dual_ext (by
    change dualFst w ((dual w).φ (dualMk w x 0)) = dualFst w (dualMk w (A.φ x) 0)
    simp) fun s => by
    change dualSnd w ((dual w).φ (dualMk w x 0)) s = dualSnd w (dualMk w (A.φ x) 0) s
    simp

/-- The inclusion into `dual w` sends `a` to the pair with first component `a` and second component
zero. -/
theorem dualInl_apply (a : A) : dualInl w a = dualMk w a 0 := rfl

/-- Functoriality of the square-zero extension. -/
private def dualMap {A' : FrobRing p} {S' : Type} [Fintype S] [DecidableEq S'] (F : Hom A A')
    (θ : S → S') (w' : S' → A') (hw : ∀ s, F (w s) = w' (θ s)) : Hom (dual w) (dual w') where
  toAlg :=
    { toFun := fun x => dualMk w' (F (dualFst w x)) fun s' => ∑ s with θ s = s', F (dualSnd w x s)
      map_one' := dual_ext (by
          rw [dualFst_mk]
          exact map_one F) fun s => by
        rw [dualSnd_mk]
        exact sum_eq_zero fun s _ => map_zero F
      map_zero' := dual_ext (by
          rw [dualFst_mk]
          exact map_zero F) fun s => by
        rw [dualSnd_mk]
        exact sum_eq_zero fun s _ => map_zero F
      map_add' := fun x y => dual_ext (by simp) fun s => by simp [sum_add_distrib]
      map_mul' := fun x y => dual_ext (by simp) fun s => by
        simp [sum_add_distrib, mul_sum]
      commutes' := fun r => dual_ext (by
          rw [dualFst_mk]
          exact AlgHomClass.commutes F r) fun s => by
        rw [dualSnd_mk]
        exact sum_eq_zero fun s _ => map_zero F }
  comm x := dual_ext (by
      change dualFst w' ((dual w').φ (dualMk w' _ _)) = dualFst w' (dualMk w' _ _)
      simp) fun s' => by
    change dualSnd w' ((dual w').φ (dualMk w' _ _)) s' = dualSnd w' (dualMk w' _ _) s'
    rw [dualSnd_φ, dualSnd_mk, dualSnd_mk, map_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun s hs => ?_
    rw [dualSnd_φ, map_mul, map_mul, map_natCast, hw, (mem_filter.mp hs).2, Hom.φ_apply]

end Dual

end FrobRing

namespace Pt.IsUniversal

variable {R : Type} [CommRing R] {S : Type} {z : S → R} {A : FrobRing p} {q : Pt z A}
  (hq : q.IsUniversal)

include hq in
/-- For a universal framed point `q` in `A`, two Frobenius-compatible maps from `A` to `dual w`
agree if their first components agree, they agree on the chosen roots, and their second components
vanish modulo `p` on lifts of the image of `q.g`. -/
private theorem hom_dual_ext {S' : Type} {w : S' → A} {G G' : Hom A (dual w)}
    (h1 : ∀ x, dualFst w (G x) = dualFst w (G' x))
    (h2 : ∀ u s, dualSnd w (G (q.b u)) s = dualSnd w (G' (q.b u)) s)
    (h3 : ∀ x r, A.red x = q.g r → ∀ s, (p : A) ∣ dualSnd w (G x) s)
    (h4 : ∀ x r, A.red x = q.g r → ∀ s, (p : A) ∣ dualSnd w (G' x) s) : G = G' := by
  refine hq.hom_ext (fun r => ?_) fun u => dual_ext (h1 _) (h2 u)
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (q.g r)
  rw [← hx, Hom.bar_mk, Hom.bar_mk, bar_eq, dual_dvd]
  refine ⟨?_, fun s => ?_⟩
  · have h5 : dualFst w (G x - G' x) = dualFst w (G x) - dualFst w (G' x) :=
      map_sub (dualFstHom w) _ _
    rw [h5, h1, sub_self]
    exact dvd_zero _
  · have h5 : dualSnd w (G x - G' x) s = dualSnd w (G x) s - dualSnd w (G' x) s := rfl
    rw [h5]
    exact dvd_sub (h3 x r hx s) (h4 x r hx s)

variable [DecidableEq S]

/-- The weights `q.b s ^ (p - 1)` in the Frobenius identity `D_φ`. -/
abbrev wt (q : Pt z A) : S → A := fun s => q.b s ^ (p - 1)

/-- The map to the square-zero extension which defines the derivations. -/
def dHom : Hom A (dual (wt q)) := hq.lift
  { g := (dualInl (wt q)).bar.comp q.g
    b := fun u => dualMk (wt q) (q.b u) (Pi.single u 1)
    φ_b := fun u => by
      have hpow (n : ℕ) : dualMk (wt q) (q.b u) (Pi.single u 1) ^ (n + 1) =
          dualMk (wt q) (q.b u ^ (n + 1)) fun s => (n + 1 : ℕ) *
            (q.b u ^ n * Pi.single (M := fun _ => A) u 1 s) := by
        induction n with
        | zero => rw [zero_add, pow_one]; exact dual_ext (by simp) fun s => by simp
        | succ n ih =>
          rw [pow_succ, ih]
          refine dual_ext (by simp [pow_succ]) fun s => ?_
          rw [dualSnd_mul, dualFst_mk, dualSnd_mk, dualFst_mk, dualSnd_mk, dualSnd_mk]
          push_cast
          ring
      obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := hp.out.pos; omega⟩
      have h1 : dualMk (wt q) (q.b u) (Pi.single u 1) ^ p =
          dualMk (wt q) (q.b u ^ p) fun s => (p : A) *
            (q.b u ^ (p - 1) * Pi.single (M := fun _ => A) u 1 s) := by
        have h2 := hpow (p - 1)
        rwa [Nat.sub_add_cancel hp.out.one_le] at h2
      rw [h1]
      refine dual_ext (by simp [q.φ_b]) fun s => ?_
      rw [dualSnd_φ, dualSnd_mk, dualSnd_mk]
      by_cases h : s = u
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    g_z := fun u => by
      have e₁ : ((dualInl (wt q)).bar.comp q.g) (z u) =
          (dual (wt q)).red (dualInl (wt q) (q.b u) ^ p) := by
        rw [RingHom.comp_apply, q.g_z, map_pow, Hom.bar_mk, map_pow]
      have e₂ : (dual (wt q)).red (dualMk (wt q) (q.b u) (Pi.single u 1)) ^ p =
          (dual (wt q)).red (dualMk (wt q) (q.b u) (Pi.single u 1) ^ p) := (map_pow _ _ _).symm
      rw [e₁, e₂, bar_eq, dual_dvd]
      have hfst (x : dual (wt q)) (n : ℕ) : dualFst (wt q) (x ^ n) = dualFst (wt q) x ^ n :=
        map_pow (dualFstHom (wt q)) x n
      have hsub (x y : dual (wt q)) :
          dualFst (wt q) (x - y) = dualFst (wt q) x - dualFst (wt q) y :=
        map_sub (dualFstHom (wt q)) x y
      have hsub' (x y : dual (wt q)) (s : S) :
          dualSnd (wt q) (x - y) s = dualSnd (wt q) x s - dualSnd (wt q) y s := rfl
      have hdvd (x : dual (wt q)) (s : S) : (p : A) ∣ dualSnd (wt q) (x ^ p) s := by
        have h1 := (dual_dvd _).mp ((dual (wt q)).φ_sub_pow x) |>.2 s
        rw [hsub', dualSnd_φ] at h1
        exact (dvd_sub_right (dvd_mul_right _ _)).mp h1
      refine ⟨?_, fun s => ?_⟩
      · rw [hsub, hfst, hfst, dualInl_apply, dualFst_mk, dualFst_mk, sub_self]
        exact dvd_zero _
      · rw [hsub']
        exact dvd_sub (hdvd _ s) (hdvd _ s) }

private theorem dHom_fst (x : A) : dualFst (wt q) (hq.dHom x) = x := by
  have h : (dualFstHom (wt q)).comp hq.dHom = Hom.id A := by
    refine hq.hom_ext (fun r => ?_) fun s => ?_
    · rw [Hom.bar_comp, dHom, hq.lift_g, Hom.bar_id]
      obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (q.g r)
      rw [RingHom.comp_apply, ← hx, Hom.bar_mk, Hom.bar_mk, dualFstHom_apply, dualInl_apply,
        dualFst_mk]
    · rw [Hom.comp_apply, dHom, hq.lift_b, dualFstHom_apply, dualFst_mk, Hom.id_apply]
  exact DFunLike.congr_fun h x

/-- The derivations of the ring of a universal framed point. -/
def D (x : A) (s : S) : A := dualSnd (wt q) (hq.dHom x) s

/-- Each derivation of a universal framed point preserves addition. -/
theorem D_add (x y : A) (s : S) : hq.D (x + y) s = hq.D x s + hq.D y s := by
  rw [D, map_add, dualSnd_add]
  rfl

/-- Each derivation of a universal framed point satisfies the product rule. -/
theorem D_mul (x y : A) (s : S) : hq.D (x * y) s = x * hq.D y s + y * hq.D x s := by
  rw [D, map_mul, dualSnd_mul, dHom_fst, dHom_fst]
  rfl

/-- The derivations of a universal framed point vanish on `p`-adic scalars. -/
theorem D_algebraMap (r : ℤ_[p]) (s : S) : hq.D (algebraMap ℤ_[p] A r) s = 0 := by
  rw [D, AlgHomClass.commutes, dualSnd_algebraMap]

private theorem D_zero (s : S) : hq.D 0 s = 0 := by
  have h := hq.D_algebraMap 0 s
  rwa [map_zero] at h

/-- The derivations of a universal framed point commute with multiplication by natural numbers. -/
theorem D_natCast_mul (n : ℕ) (x : A) (s : S) : hq.D (n * x) s = n * hq.D x s := by
  have h := hq.D_algebraMap n s
  rw [map_natCast] at h
  rw [D_mul, h, mul_zero, add_zero]

/-- The derivative in direction `s` of the universal root at `u` is `1` if `u = s` and `0`
otherwise. -/
theorem D_b (u s : S) : hq.D (q.b u) s = Pi.single (M := fun _ => A) u 1 s := by
  rw [D, dHom, hq.lift_b, dualSnd_mk]

/-- For a universal point, the derivative of Frobenius in direction `s` is Frobenius of the
derivative multiplied by `p * q.b s ^ (p - 1)`. -/
theorem D_φ (x : A) (s : S) : hq.D (A.φ x) s = p * (q.b s ^ (p - 1) * A.φ (hq.D x s)) := by
  rw [D, ← Hom.φ_apply, dualSnd_φ]
  rfl

private theorem D_dvd {x : A} {r : R} (hx : A.red x = q.g r) (s : S) : (p : A) ∣ hq.D x s := by
  have h1 : hq.dHom.bar (q.g r) = (dualInl (wt q)).bar (q.g r) := by
    rw [dHom, hq.lift_g]
    rfl
  rw [← hx, Hom.bar_mk, Hom.bar_mk, bar_eq, dual_dvd] at h1
  have h2 := h1.2 s
  have h3 : dualSnd (wt q) (hq.dHom x - dualInl (wt q) x) s = hq.D x s - 0 := by
    change dualSnd (wt q) (hq.dHom x) s - dualSnd (wt q) (dualInl (wt q) x) s = _
    rw [dualInl_apply, dualSnd_mk]
    rfl
  rwa [h3, sub_zero] at h2

/-- For compatible universal points and finite source index set, each derivation of an image is the
sum of the transported derivations over the corresponding fibre. -/
theorem D_map [Fintype S] {R' S' : Type} [CommRing R'] [DecidableEq S'] {z' : S' → R'}
    {A' : FrobRing p} {q' : Pt z' A'} (hq' : q'.IsUniversal) (F : Hom A A') (f : R → R')
    (θ : S → S') (hg : ∀ r, F.bar (q.g r) = q'.g (f r)) (hb : ∀ s, F (q.b s) = q'.b (θ s))
    (x : A) (s' : S') : hq'.D (F x) s' = ∑ s with θ s = s', F (hq.D x s) := by
  let G₁ : Hom A (dual (wt q')) := hq'.dHom.comp F
  let G₂ : Hom A (dual (wt q')) :=
    (dualMap (wt q) F θ (wt q') fun s => by rw [map_pow, hb]).comp hq.dHom
  have h₂ (x : A) (s' : S') : dualSnd (wt q') (G₂ x) s' = ∑ s with θ s = s', F (hq.D x s) :=
    congrFun (dualSnd_mk _ _) s'
  have h : G₁ = G₂ := by
    refine hq.hom_ext (fun r => ?_) fun u => ?_
    · obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (q.g r)
      rw [← hx, Hom.bar_mk, Hom.bar_mk, bar_eq, dual_dvd]
      refine ⟨?_, fun s => ?_⟩
      · have h5 : dualFst (wt q') (G₁ x - G₂ x) =
            dualFst (wt q') (hq'.dHom (F x)) - dualFst (wt q') (G₂ x) :=
          map_sub (dualFstHom (wt q')) _ _
        have h6 : dualFst (wt q') (G₂ x) = F x :=
          (dualFst_mk _ _).trans (congrArg F (hq.dHom_fst x))
        rw [h5, h6, dHom_fst, sub_self]
        exact dvd_zero _
      · have h5 : dualSnd (wt q') (G₁ x - G₂ x) s = hq'.D (F x) s - dualSnd (wt q') (G₂ x) s := rfl
        rw [h5, h₂]
        refine dvd_sub (hq'.D_dvd (r := f r) ?_ s) (dvd_sum fun t _ => ?_)
        · rw [← hg, ← hx]
          rfl
        · have h6 := map_dvd F (hq.D_dvd hx t)
          rwa [map_natCast] at h6
    · refine dual_ext ?_ fun s => ?_
      · have h6 : dualFst (wt q') (G₂ (q.b u)) = F (q.b u) :=
          (dualFst_mk _ _).trans (congrArg F (hq.dHom_fst _))
        exact (hq'.dHom_fst _).trans h6.symm
      · rw [h₂]
        change hq'.D (F (q.b u)) s = _
        rw [hb, D_b]
        by_cases h : θ u = s
        · rw [sum_eq_single_of_mem u (mem_filter.mpr ⟨mem_univ _, h⟩) fun t _ ht => by
            rw [D_b, Pi.single_eq_of_ne ht, map_zero], D_b, Pi.single_eq_same, map_one, h,
            Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne (Ne.symm h), sum_eq_zero fun t ht => ?_]
          have h7 : t ≠ u := fun h8 => h (h8 ▸ (mem_filter.mp ht).2)
          rw [D_b, Pi.single_eq_of_ne h7, map_zero]
  exact (congrArg (fun G : Hom A (dual (wt q')) => dualSnd (wt q') (G x) s') h).trans (h₂ x s')

/-- The derivations of a universal framed point commute. -/
theorem D_comm (x : A) (s t : S) : hq.D (hq.D x s) t = hq.D (hq.D x t) s := by
  by_cases hst : s = t
  · rw [hst]
  let c : A → A := fun x => hq.D (hq.D x s) t - hq.D (hq.D x t) s
  have hpow (u v : S) (h : v ≠ u) (n : ℕ) : hq.D (q.b u ^ n) v = 0 := by
    induction n with
    | zero =>
      have h1 := hq.D_algebraMap 1 v
      rwa [map_one, ← pow_zero (q.b u)] at h1
    | succ n ih => rw [pow_succ, D_mul, ih, D_b, Pi.single_eq_of_ne h, mul_zero, mul_zero, add_zero]
  have hφ (u v : S) (h : v ≠ u) (x : A) : hq.D (hq.D (A.φ x) u) v =
      p * (p * (q.b u ^ (p - 1) * q.b v ^ (p - 1) * A.φ (hq.D (hq.D x u) v))) := by
    rw [D_φ, D_natCast_mul, D_mul, hpow u v h, D_φ]
    ring
  let w : Unit → A := fun _ => p * (q.b s ^ (p - 1) * q.b t ^ (p - 1))
  let G : Hom A (dual w) :=
    { toAlg :=
        { toFun := fun x => dualMk w x fun _ => c x
          map_one' := dual_ext (by rw [dualFst_mk]; rfl) fun _ => by
            have h1 (u : S) : hq.D 1 u = 0 := by
              have h2 := hq.D_algebraMap 1 u
              rwa [map_one] at h2
            rw [dualSnd_mk]
            change hq.D (hq.D 1 s) t - hq.D (hq.D 1 t) s = 0
            simp only [h1, D_zero, sub_zero]
          map_zero' := dual_ext (by rw [dualFst_mk]; rfl) fun _ => by
            rw [dualSnd_mk]
            change hq.D (hq.D 0 s) t - hq.D (hq.D 0 t) s = 0
            simp only [D_zero, sub_zero]
          map_add' := fun x y => dual_ext (by simp) fun _ => by
            simp only [dualSnd_mk, dualSnd_add, c, D_add]
            ring
          map_mul' := fun x y => dual_ext (by simp) fun _ => by
            simp only [dualSnd_mk, dualSnd_mul, dualFst_mk, c, D_mul, D_add]
            ring
          commutes' := fun r => dual_ext (by rw [dualFst_mk, dualFst_algebraMap]) fun _ => by
            rw [dualSnd_mk, dualSnd_algebraMap]
            change hq.D (hq.D _ s) t - hq.D (hq.D _ t) s = 0
            simp only [D_algebraMap, D_zero, sub_zero] }
      comm := fun x => dual_ext (by
          change dualFst w ((dual w).φ (dualMk w _ _)) = dualFst w (dualMk w _ _)
          simp) fun _ => by
        change dualSnd w ((dual w).φ (dualMk w _ _)) _ = dualSnd w (dualMk w _ _) _
        rw [dualSnd_φ, dualSnd_mk, dualSnd_mk]
        change _ = hq.D (hq.D (A.φ x) s) t - hq.D (hq.D (A.φ x) t) s
        rw [hφ s t (Ne.symm hst), hφ t s hst, map_sub]
        ring }
  have hG : G = dualInl w := by
    refine hq.hom_dual_ext (fun x => ?_) (fun u _ => ?_) (fun x r hx _ => ?_) fun x r hx _ => ?_
    · change dualFst w (dualMk w _ _) = dualFst w (dualMk w _ _)
      rw [dualFst_mk, dualFst_mk]
    · change dualSnd w (dualMk w _ _) _ = dualSnd w (dualMk w _ _) _
      rw [dualSnd_mk, dualSnd_mk]
      have h1 (v u : S) : hq.D (Pi.single (M := fun _ => A) u 1 v) = 0 := by
        funext y
        by_cases h : v = u
        · subst h
          rw [Pi.single_eq_same]
          have h2 := hq.D_algebraMap 1 y
          rwa [map_one] at h2
        · rw [Pi.single_eq_of_ne h, D_zero]
          rfl
      change hq.D (hq.D _ s) t - hq.D (hq.D _ t) s = 0
      rw [D_b, D_b, h1, h1]
      simp
    · change (p : A) ∣ dualSnd w (dualMk w _ _) _
      rw [dualSnd_mk]
      obtain ⟨a, ha⟩ := hq.D_dvd hx s
      obtain ⟨b, hb⟩ := hq.D_dvd hx t
      change (p : A) ∣ hq.D (hq.D x s) t - hq.D (hq.D x t) s
      rw [ha, hb, D_natCast_mul, D_natCast_mul]
      exact dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
    · change (p : A) ∣ dualSnd w (dualMk w _ _) _
      rw [dualSnd_mk]
      exact dvd_zero _
  have h1 : dualSnd w (G x) () = dualSnd w (dualInl w x) () := by rw [hG]
  rw [dualInl_apply, dualSnd_mk] at h1
  have h2 : dualSnd w (G x) () = c x := congrFun (dualSnd_mk _ _) ()
  exact sub_eq_zero.mp (h2.symm.trans h1)

end Pt.IsUniversal

end MathlibExt.CrystallineComparison.Internal

end

/-!
## The derivation in the direction of an adjoined root

Let `A` carry a universal point for a finite family with decidable equality, and let
`A' = A.adjoin y` carry a universal point extending it along `adjoinOf A y`, with new root
`adjoinRoot A y`. Modulo `p`, the derivation of `A'` in the direction of the new root is surjective
and its kernel is the image of `A` (`exists_D_none`, `exists_of_D_none`).
-/

@[expose] public noncomputable section

open MvPolynomial Finset MathlibExt.CrystallineComparison.Internal.RankOneRoot

namespace MathlibExt.CrystallineComparison.Internal

open FrobRing

variable {p : ℕ} [hp : Fact p.Prime]

section Reduction

variable {B B' : Type} [CommRing B] [CommRing B'] (χ : Poly p →+* B) (κ : B →+* B')

/-- Base change of the extension by a `p`-th root. -/
private def extMap : Ext χ →+* Ext (κ.comp χ) :=
  Ext.lift χ ((algebraMap B' (Ext (κ.comp χ))).comp κ) (var (κ.comp χ)) fun t => var_psi _ t

private theorem extMap_algebraMap (b : B) :
    extMap χ κ (algebraMap B (Ext χ) b) = algebraMap B' (Ext (κ.comp χ)) (κ b) :=
  Ext.lift_algebraMap _ _ _ _ b

private theorem extMap_var (t : Poly p) : extMap χ κ (var χ t) = var (κ.comp χ) t :=
  Ext.lift_var _ _ _ _ t

private theorem extMap_der (x : Ext χ) :
    extMap χ κ (Ext.der χ x) = Ext.der (κ.comp χ) (extMap χ κ x) := by
  refine Ext.induction χ x (fun b t => ?_) fun x y hx hy => ?_
  · rw [Ext.der_mul_var, map_mul, map_mul, extMap_algebraMap, extMap_var, extMap_var,
      Ext.der_mul_var]
  · rw [map_add, map_add, map_add, map_add, hx, hy]

private theorem extMap_surjective (hκ : Function.Surjective κ) :
    Function.Surjective (extMap χ κ) := by
  intro x
  refine Ext.induction _ x (fun b t => ?_) fun x y hx hy => ?_
  · obtain ⟨b, rfl⟩ := hκ b
    exact ⟨algebraMap B (Ext χ) b * var χ t, by rw [map_mul, extMap_algebraMap, extMap_var]⟩
  · obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    exact ⟨x + y, map_add _ _ _⟩

private theorem repr_extMap (x : Ext χ) (α : Res p) :
    (Ext.basis (κ.comp χ)).repr (extMap χ κ x) α = κ ((Ext.basis χ).repr x α) := by
  have h : x ∈ Submodule.span B (Set.range (Ext.basis χ)) := by
    rw [(Ext.basis χ).span_eq]
    exact Submodule.mem_top
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨β, rfl⟩ := hx
    have h1 : extMap χ κ (Ext.basis χ β) = Ext.basis (κ.comp χ) β := by
      rw [Ext.basis_apply, Ext.basis_apply, extMap_var]
    classical
    rw [h1, Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.single_apply,
      Finsupp.single_apply]
    split_ifs <;> simp
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  | smul b x _ hx =>
    rw [Algebra.smul_def, map_mul, extMap_algebraMap, ← Algebra.smul_def, ← Algebra.smul_def,
      map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, hx, smul_eq_mul, smul_eq_mul,
      map_mul]

/-- An element whose image modulo `p` vanishes is divisible by `p`. -/
private theorem dvd_of_extMap (x : Ext χ)
    (hx : extMap χ (Ideal.Quotient.mk (Ideal.span {(p : B)})) x = 0) :
    (p : Ext χ) ∣ x := by
  rw [← (Ext.basis χ).linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
  refine dvd_sum fun α _ => ?_
  have h1 := repr_extMap χ (Ideal.Quotient.mk (Ideal.span {(p : B)})) x α
  rw [hx, map_zero, Finsupp.zero_apply, eq_comm, Ideal.Quotient.eq_zero_iff_dvd] at h1
  obtain ⟨c, hc⟩ := h1
  rw [hc, Algebra.smul_def, map_mul, map_natCast, mul_assoc]
  exact dvd_mul_right _ _

private theorem dvd_of_algebraMap (b : B) (hb : (p : Ext χ) ∣ algebraMap B (Ext χ) b) :
    (p : B) ∣ b := by
  obtain ⟨x, hx⟩ := hb
  let α : Res p := ⟨0, fun _ => hp.out.pos⟩
  have h1 : Ext.basis χ α = 1 := by
    rw [Ext.basis_apply]
    exact map_one _
  have h2 : algebraMap B (Ext χ) b = b • Ext.basis χ α := by rw [h1, Algebra.algebraMap_eq_smul_one]
  have h3 : (p : Ext χ) * x = (p : B) • x := by rw [Algebra.smul_def, map_natCast]
  refine ⟨(Ext.basis χ).repr x α, ?_⟩
  have h4 := congrArg (fun y => (Ext.basis χ).repr y α) (h2.symm.trans (hx.trans h3))
  simpa using h4

end Reduction

section PreOf

variable (A : FrobRing p) (y : A)

/-- The map from the uncompleted extension by a root. -/
def preOf : Pre A y →ₐ[ℤ_[p]] A.adjoin y := toCompl p (Pre A y)

private theorem preOf_algebraMap (a : A) :
    preOf A y (algebraMap A (Pre A y) a) = adjoinOf A y a := rfl

/-- Every element of `A.adjoin y` is congruent modulo `p` to the image of an element of `Pre A
y`. -/
theorem exists_preOf (x : A.adjoin y) : ∃ u, (p : A.adjoin y) ∣ x - preOf A y u := by
  have h := exists_toCompl (C := Pre A y) 1 x
  rwa [pow_one] at h

/-- If the image of an element of `Pre A y` in `A.adjoin y` is divisible by `p`, then so is that
element. -/
theorem dvd_of_preOf {u : Pre A y} (h : (p : A.adjoin y) ∣ preOf A y u) :
    (p : Pre A y) ∣ u := by
  have h1 := dvd_of_toCompl (C := Pre A y) 1 (c := u) (by rw [pow_one]; exact h)
  rwa [pow_one] at h1

end PreOf

namespace Pt.IsUniversal

variable {R : Type} [CommRing R] {S : Type} [Finite S] [DecidableEq S] {z : S → R}
  {z' : Option S → R} {A : FrobRing p} {q : Pt z A} (hq : q.IsUniversal) (y : A)
  {q' : Pt z' (A.adjoin y)} (hq' : q'.IsUniversal)
  (hg : ∀ r, q'.g r = (Hom.bar (A := A) (B := A.adjoin y)
    ⟨adjoinOf A y, adjoinOf_φ A y⟩) (q.g r))
  (hb : ∀ s, q'.b (some s) = adjoinOf A y (q.b s)) (hbn : q'.b none = adjoinRoot A y)

include hq hg hb

/-- For compatible universal points on a finite family and its extension by one coordinate, the
derivations at the original indices restrict to the base derivations. -/
theorem D_adjoinOf_some (a : A) (s : S) :
    hq'.D (adjoinOf A y a) (some s) = adjoinOf A y (hq.D a s) := by
  let _ := Fintype.ofFinite S
  have h := hq.D_map hq' ⟨adjoinOf A y, adjoinOf_φ A y⟩ id some (fun r => (hg r).symm)
    (fun s => (hb s).symm) a (some s)
  refine h.trans ?_
  have h1 : (univ.filter fun t : S => some t = some s) = {s} := by ext t; simp
  rw [h1, sum_singleton]
  rfl

/-- For compatible universal points on a finite family and its one-coordinate extension over
`A.adjoin y`, the derivative in the new direction vanishes on the base. -/
theorem D_adjoinOf_none (a : A) : hq'.D (adjoinOf A y a) none = 0 := by
  let _ := Fintype.ofFinite S
  have h := hq.D_map hq' ⟨adjoinOf A y, adjoinOf_φ A y⟩ id some (fun r => (hg r).symm)
    (fun s => (hb s).symm) a none
  refine h.trans ?_
  have h1 : (univ.filter fun t : S => some t = none) = ∅ := by ext t; simp
  rw [h1, sum_empty]

include hbn

/-- The derivation in the direction of the new root, on the uncompleted extension. -/
private theorem D_preOf_none (u : Pre A y) :
    hq'.D (preOf A y u) none = preOf A y (Ext.der _ u) := by
  let A' := A.adjoin y
  let ν : Poly p →+* A' := (preOf A y).toRingHom.comp (var (cls A y))
  let δ : Poly p → A' := fun t => hq'.D (ν t) none - ν (der p t)
  have hδadd (s t : Poly p) : δ (s + t) = δ s + δ t := by
    simp only [δ, map_add, D_add]
    ring
  have hδmul (s t : Poly p) : δ (s * t) = ν s * δ t + ν t * δ s := by
    simp only [δ, map_mul, D_mul, Derivation.leibniz, smul_eq_mul, map_add]
    ring
  have hδC (r : ℤ_[p]) : δ (C r) = 0 := by
    have h1 : ν (C r) = algebraMap ℤ_[p] A' r := by
      change preOf A y (var _ (C r)) = _
      rw [var_C _ (cls_C A y)]
      exact (preOf A y).commutes r
    change hq'.D (ν (C r)) none - ν (der p (C r)) = 0
    rw [h1, show der p (C r) = 0 from (der p).map_algebraMap r, map_zero, sub_zero]
    exact hq'.D_algebraMap r none
  have hδψ (t : Poly p) : δ (psi p t) = 0 := by
    have h1 : ν (psi p t) = adjoinOf A y (cls A y t) := by
      change preOf A y (var _ (psi p t)) = _
      rw [var_psi]
      rfl
    change hq'.D (ν (psi p t)) none - ν (der p (psi p t)) = 0
    rw [h1, der_psi, map_zero, sub_zero]
    exact hq.D_adjoinOf_none y hq' hg hb _
  have hδ0 : δ (X 0) = 0 := by
    have h1 : ν (X 0) = q'.b none := hbn.symm
    simp only [δ, h1, D_b, Pi.single_eq_same, der, mkDerivation_X, dval_zero, map_one, sub_self]
  have hδpow (t : Poly p) (ht : δ t = 0) (n : ℕ) : δ (t ^ n) = 0 := by
    induction n with
    | zero => rw [pow_zero, ← C_1, hδC]
    | succ n ih => rw [pow_succ, hδmul, ih, ht, mul_zero, mul_zero, add_zero]
  have hδsum (I : Finset ℕ) (f : ℕ → Poly p) (hf : ∀ i ∈ I, δ (f i) = 0) :
      δ (∑ i ∈ I, f i) = 0 := by
    induction I using Finset.induction_on with
    | empty => rw [sum_empty, ← C_0, hδC]
    | insert i I hi ih =>
      rw [sum_insert hi, hδadd, hf i (mem_insert_self i I),
        ih fun j hj => hf j (mem_insert_of_mem hj), add_zero]
  have hδX (n : ℕ) : δ (X n) = 0 := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have h1 : δ (wittPolynomial p ℤ_[p] n) = 0 := by
        cases n with
        | zero => rw [wittPolynomial_zero]; exact hδ0
        | succ n => rw [← psi_witt]; exact hδψ _
      rw [witt_succ_expand, hδadd, hδmul, hδC, mul_zero, add_zero,
        hδsum _ _ fun i hi => by
          rw [hδmul, hδC, mul_zero, add_zero, hδpow _ (ih i (mem_range.mp hi)), mul_zero],
        add_zero] at h1
      have h2 : ν (C ((p : ℤ_[p]) ^ n)) = (p : A') ^ n := by
        rw [map_pow, map_pow, map_natCast, map_natCast]
      rw [h2] at h1
      exact (isLeftRegular_of_non_zero_divisor (p : A') A'.torsionFree).pow n
        (h1.trans (mul_zero _).symm)
  have hδ (t : Poly p) : δ t = 0 := by
    induction t using MvPolynomial.induction_on with
    | C a => exact hδC a
    | add s t hs ht => rw [hδadd, hs, ht, add_zero]
    | mul_X t n ht => rw [hδmul, ht, hδX, mul_zero, mul_zero, add_zero]
  refine Ext.induction _ u (fun a t => ?_) fun u v hu hv => ?_
  · have h1 : hq'.D (preOf A y (var _ t)) none = preOf A y (var _ (der p t)) :=
      sub_eq_zero.mp (hδ t)
    rw [Ext.der_mul_var, map_mul, map_mul, preOf_algebraMap, D_mul,
      hq.D_adjoinOf_none y hq' hg hb, mul_zero, add_zero, h1]
  · rw [map_add, map_add, map_add, D_add, hu, hv]

/-- **Integration modulo `p`.** For a compatible extension of a finite family with the prescribed
new root, the derivation in the new direction is surjective modulo `p`. -/
theorem exists_D_none (x : A.adjoin y) :
    ∃ x' : A.adjoin y, (p : A.adjoin y) ∣ hq'.D x' none - x := by
  obtain ⟨u, hu⟩ := exists_preOf A y x
  obtain ⟨w, hw⟩ := Ext.exists_der_eq ((Ideal.Quotient.mk (Ideal.span {(p : A)})).comp (cls A y))
    natCast_bar (extMap _ (Ideal.Quotient.mk (Ideal.span {(p : A)})) u)
  obtain ⟨v, rfl⟩ := extMap_surjective (cls A y) (Ideal.Quotient.mk (Ideal.span {(p : A)}))
    Ideal.Quotient.mk_surjective w
  have h1 : (p : Pre A y) ∣ Ext.der _ v - u := by
    refine dvd_of_extMap _ _ ?_
    rw [map_sub, extMap_der, hw, sub_self]
  have h2 := map_dvd (preOf A y) h1
  rw [map_natCast, map_sub] at h2
  refine ⟨preOf A y v, ?_⟩
  rw [hq.D_preOf_none y hq' hg hb hbn]
  have h3 : preOf A y (Ext.der _ v) - x =
      (preOf A y (Ext.der _ v) - preOf A y u) - (x - preOf A y u) := by ring
  rw [h3]
  exact dvd_sub h2 hu

/-- **Constants modulo `p`.** For a compatible extension of a finite family with the prescribed new
root, an element with derivative zero modulo `p` in the new direction comes from the base modulo
`p`. -/
theorem exists_of_D_none (x : A.adjoin y) (hx : (p : A.adjoin y) ∣ hq'.D x none) :
    ∃ a : A, (p : A.adjoin y) ∣ x - adjoinOf A y a := by
  obtain ⟨u, w, hw⟩ := exists_preOf A y x
  have h1 : x = preOf A y u + (p : A.adjoin y) * w := by rw [← hw]; ring
  have h2 : (p : A.adjoin y) ∣ preOf A y (Ext.der _ u) := by
    rw [h1, D_add, D_natCast_mul, hq.D_preOf_none y hq' hg hb hbn] at hx
    exact (dvd_add_left (dvd_mul_right _ _)).mp hx
  have h4 : Ext.der _ (extMap (cls A y) (Ideal.Quotient.mk (Ideal.span {(p : A)})) u) = 0 := by
    obtain ⟨v, hv⟩ := dvd_of_preOf A y h2
    rw [← extMap_der, hv, map_mul, map_natCast, Ext.natCast_eq_zero _ natCast_bar, zero_mul]
  obtain ⟨b, hb'⟩ := Ext.exists_eq_algebraMap _ natCast_bar h4
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨a, ?_⟩
  have h5 : (p : Pre A y) ∣ u - algebraMap A (Pre A y) a := by
    refine dvd_of_extMap _ _ ?_
    rw [map_sub, hb', extMap_algebraMap, sub_self]
  have h6 := map_dvd (preOf A y) h5
  rw [map_natCast, map_sub, preOf_algebraMap] at h6
  have h7 : x - adjoinOf A y a = (x - preOf A y u) + (preOf A y u - adjoinOf A y a) := by ring
  rw [h7]
  exact dvd_add ⟨w, hw⟩ h6

end Pt.IsUniversal

/-- The base embeds modulo `p` into the ring with an adjoined root. -/
theorem dvd_of_adjoinOf {A : FrobRing p} (y a : A) (h : (p : A.adjoin y) ∣ adjoinOf A y a) :
    (p : A) ∣ a :=
  dvd_of_algebraMap _ a (dvd_of_preOf A y h)

end MathlibExt.CrystallineComparison.Internal

end

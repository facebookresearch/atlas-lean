/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.Harmonic.Bounds
public import MathlibExt.NumberTheory.DivisorCountBound
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.LinearCombination

/-!
# Internal lemmas for the count of the split `D₄` cubic surface

The asymptotic count is due to P. Le Boudec, *Affine congruences and rational points on a certain
cubic surface*, Algebra Number Theory 8 (2014), 1259–1296, arXiv:1207.2685; it is formalized here.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.D4CubicSurfaceManinCount.Internal

namespace Descent
open Filter

abbrev Vec := Fin 4 → ℤ

def points (B : ℝ) : Set Vec :=
  {x | (∀ k : ℤ, (∀ i, k ∣ x i) → IsUnit k) ∧
    x 0 * (x 1 + x 2 + x 3) ^ 2 = x 1 * x 2 * x 3 ∧ x 1 * x 2 * x 3 ≠ 0 ∧
    ∀ i, (|x i| : ℝ) ≤ B}

def positive (B : ℝ) := {x ∈ points B | 0 < x 1 + x 2 + x 3}

@[ext] structure Frame where
  q : ℤ
  d : ℤ
  a : ℤ
  b : ℤ
  c : ℤ

structure Valid (p : Frame) : Prop where
  hq : 0 < p.q
  hd : 0 < p.d
  ha : 0 < p.a
  hb : 0 < p.b
  hc : 0 < p.c
  key : p.q ^ 2 = p.d * (p.a * p.b * p.c)
  ab : IsRelPrime p.a p.b
  ac : IsRelPrime p.a p.c
  bc : IsRelPrime p.b p.c

@[ext] structure Triple where
  u : ℤ
  v : ℤ
  w : ℤ

def vect (p : Frame) (t : Triple) : Vec :=
  ![t.u * t.v * t.w, p.d * (p.a * t.u), p.d * (p.b * t.v), p.d * (p.c * t.w)]

structure Fiber (B : ℝ) (p : Frame) (t : Triple) : Prop where
  lin : p.a * t.u + p.b * t.v + p.c * t.w = p.q
  nz : t.u * t.v * t.w ≠ 0
  cop : IsRelPrime p.d (t.u * t.v * t.w)
  ca : IsRelPrime p.a (t.v * t.w)
  cb : IsRelPrime p.b (t.u * t.w)
  cc : IsRelPrime p.c (t.u * t.v)
  ht : ∀ i, (|(vect p t) i| : ℝ) ≤ B

@[ext] structure Spine where
  r : ℤ
  i : ℤ
  j : ℤ
  k : ℤ
  l : ℤ
  m : ℤ
  n : ℤ

def Spine.frame (s : Spine) : Frame :=
  ⟨s.r * (s.i * s.l * (s.j * s.m) * (s.k * s.n)), s.r ^ 2 * (s.i * s.j * s.k),
    s.i * s.l ^ 2, s.j * s.m ^ 2, s.k * s.n ^ 2⟩

structure Good (s : Spine) : Prop where
  hr : 0 < s.r
  hi : 0 < s.i
  hj : 0 < s.j
  hk : 0 < s.k
  hl : 0 < s.l
  hm : 0 < s.m
  hn : 0 < s.n
  cop : IsRelPrime s.r (s.l * s.m * s.n)
  ab : IsRelPrime (s.i * s.l) (s.j * s.m)
  ac : IsRelPrime (s.i * s.l) (s.k * s.n)
  bc : IsRelPrime (s.j * s.m) (s.k * s.n)

def lattice (B : ℝ) := {z : Spine × Triple | Good z.1 ∧ Fiber B z.1.frame z.2}

def Prim (x y z : ℤ) := ∀ e : ℤ, e ∣ x → e ∣ y → e ∣ z → IsUnit e

private lemma prim_iff {x y z : ℤ} : Prim x y z ↔ gcd (gcd x y) z = 1 := by
  constructor
  · intro h
    apply Int.dvd_antisymm (by rw [← Int.coe_gcd]; positivity) zero_le_one _ (one_dvd _)
    exact (h _ ((gcd_dvd_left _ _).trans (gcd_dvd_left _ _))
      ((gcd_dvd_left _ _).trans (gcd_dvd_right _ _)) (gcd_dvd_right _ _)).dvd
  · intro h e hx hy hz
    exact isUnit_iff_dvd_one.mpr (h ▸ dvd_gcd (dvd_gcd hx hy) hz : e ∣ (1 : ℤ))

lemma gcd_pos {x y : ℤ} (hx : x ≠ 0) : 0 < gcd x y := by
  rw [← Int.coe_gcd]; exact_mod_cast Int.gcd_pos_of_ne_zero_left y hx

private lemma gcd_scaled {a x y : ℤ} (ha : 0 < a) (h : IsRelPrime x y) :
    gcd (a * x) (a * y) = a := by
  have h1 := gcd_greatest (one_dvd x) (one_dvd y) (fun _ hx hy => (h hx hy).dvd)
  rw [gcd_mul_left, h1, normalize_one, mul_one, ← Int.abs_eq_normalize, abs_of_pos ha]

private lemma gcd_three {d x y z : ℤ} (hd : 0 < d) :
    gcd (gcd (d * x) (d * y)) (d * z) = d * gcd (gcd x y) z := by
  rw [gcd_mul_left, ← Int.abs_eq_normalize, abs_of_pos hd, gcd_mul_left,
    ← Int.abs_eq_normalize, abs_of_pos hd]

private lemma offdiag {a q x y z : ℤ} (h : Prim x y z) (hax : a ∣ x)
    (hs : x + y + z = q) (ha : a ∣ q ^ 2) : IsRelPrime a y := by
  intro e he hey
  have hex := he.trans hax
  have hc : IsRelPrime e q := by
    intro l le lq
    apply h l (le.trans hex) (le.trans hey)
    rw [← hs] at lq
    exact (dvd_add_right (dvd_add (le.trans hex) (le.trans hey))).mp lq
  exact (hc.mul_right hc).isUnit_of_dvd (by rw [← sq]; exact he.trans ha)

private lemma pos_split {g x y : ℤ} (hg : 0 < g) (h : g ∣ x * y) :
    ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ a ∣ x ∧ b ∣ y ∧ g = a * b := by
  obtain ⟨a,b,hx,hy,hab⟩ := exists_dvd_and_dvd_of_dvd_mul h
  have hn := mul_ne_zero_iff.mp (show a * b ≠ 0 by rw [← hab]; exact hg.ne')
  exact ⟨|a|, |b|, abs_pos.mpr hn.1, abs_pos.mpr hn.2, (abs_dvd _ _).mpr hx,
    (abs_dvd _ _).mpr hy, by rw [← abs_mul, ← hab, abs_of_pos hg]⟩

variable {B : ℝ} {p : Frame} {t : Triple}

private lemma Fiber.primitive (f : Fiber B p t) (h : Valid p) :
    Prim (p.a * t.u) (p.b * t.v) (p.c * t.w) := by
  intro e hx hy hz
  have hq : e ∣ p.q := f.lin ▸ dvd_add (dvd_add hx hy) hz
  have ha := (h.ab.mul_right f.ca.of_mul_right_left).of_dvd_right hy
  have hb := (h.ab.symm.mul_right f.cb.of_mul_right_left).of_dvd_right hx
  have hc := (h.ac.symm.mul_right f.cc.of_mul_right_left).of_dvd_right hx
  have ed : e ∣ p.d := ((ha.mul_left hb).mul_left hc).symm.dvd_of_dvd_mul_right
    (by rw [← h.key]; exact dvd_pow hq (by decide))
  exact f.cop ed (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (ha.symm.dvd_of_dvd_mul_left hx) _) _)

private lemma Fiber.mem (f : Fiber B p t) (h : Valid p) : vect p t ∈ positive B := by
  have hs : vect p t 1 + vect p t 2 + vect p t 3 = p.d * p.q := by
    change p.d * (p.a * t.u) + p.d * (p.b * t.v) + p.d * (p.c * t.w) = _
    rw [← mul_add, ← mul_add, f.lin]
  have hprod : vect p t 1 * vect p t 2 * vect p t 3 = t.u * t.v * t.w * (p.d * p.q)^2 := by
    change p.d * (p.a * t.u) * (p.d * (p.b * t.v)) * (p.d * (p.c * t.w)) = _
    rw [mul_pow, h.key]; ring
  refine ⟨⟨?_, ?_, ?_, f.ht⟩, hs.symm ▸ mul_pos h.hd h.hq⟩
  · intro e he
    apply f.cop _ (he 0)
    have hd := dvd_gcd (dvd_gcd (he 1) (he 2)) (he 3)
    change e ∣ gcd (gcd (p.d * (p.a * t.u)) (p.d * (p.b * t.v))) (p.d * (p.c * t.w)) at hd
    rwa [gcd_three h.hd, prim_iff.mp (f.primitive h), mul_one] at hd
  · rw [hs, hprod]; rfl
  · rw [hprod]
    exact mul_ne_zero f.nz (pow_ne_zero _ (mul_pos h.hd h.hq).ne')

private lemma Fiber.recover (f : Fiber B p t) (h : Valid p) :
    gcd (p.q ^ 2) (p.a * t.u) = p.a ∧ gcd (p.q ^ 2) (p.b * t.v) = p.b ∧
    gcd (p.q ^ 2) (p.c * t.w) = p.c := by
  rw [h.key]
  refine ⟨?_, ?_, ?_⟩
  · rw [show p.d * (p.a * p.b * p.c) = p.a * (p.d * p.b * p.c) by ring]
    exact gcd_scaled h.ha ((f.cop.of_mul_right_left.of_mul_right_left.mul_left
      f.cb.of_mul_right_left).mul_left f.cc.of_mul_right_left)
  · rw [show p.d * (p.a * p.b * p.c) = p.b * (p.d * p.a * p.c) by ring]
    exact gcd_scaled h.hb ((f.cop.of_mul_right_left.of_mul_right_right.mul_left
      f.ca.of_mul_right_left).mul_left f.cc.of_mul_right_right)
  · rw [show p.d * (p.a * p.b * p.c) = p.c * (p.d * p.a * p.b) by ring]
    exact gcd_scaled h.hc ((f.cop.of_mul_right_right.mul_left
      f.ca.of_mul_right_right).mul_left f.cb.of_mul_right_right)

structure Leg (q a i l : ℤ) : Prop where
  hi : 0 < i
  hl : 0 < l
  eq : a = i * l ^ 2
  gc : gcd a q = i * l

lemma leg_exists {q a : ℤ} (ha : 0 < a) (h : a ∣ q ^ 2) :
    ∃ i l, Leg q a i l := by
  obtain ⟨l,r,ea,eq,hc⟩ := extract_gcd a q
  have he : 0 < gcd a q := gcd_pos ha.ne'
  have hl := Int.pos_of_mul_pos_right (ea ▸ ha : 0 < gcd a q * l) he
  have hc' : IsRelPrime l r := fun _ dx dy => isUnit_of_dvd_unit (dvd_gcd dx dy) hc
  have hl' : l ∣ gcd a q * (r ^ 2) := by
    apply (mul_dvd_mul_iff_left he.ne').mp
    rw [← ea, ← mul_assoc, ← sq, ← mul_pow, ← eq]; exact h
  obtain ⟨i,ei⟩ := (hc'.mul_right hc').dvd_of_dvd_mul_right
    (show l ∣ gcd a q * (r * r) by rw [← sq]; exact hl')
  exact ⟨i,l,Int.pos_of_mul_pos_right (ei ▸ he : 0 < l*i) hl,hl,
    by calc a = gcd a q * l := ea
            _ = i * l ^ 2 := by rw [ei]; ring,
    by rw [ei,mul_comm]⟩

private lemma Leg.unique {q a i l i' l' : ℤ} (h : Leg q a i l) (h' : Leg q a i' l') :
    i = i' ∧ l = l' := by
  have el : l = l' := by
    apply mul_left_cancel₀ (show gcd a q ≠ 0 by rw [h.gc]; exact (mul_pos h.hi h.hl).ne')
    calc gcd a q * l = a := by rw [h.gc, h.eq]; ring
         _ = gcd a q * l' := by rw [h'.gc, h'.eq]; ring
  exact ⟨mul_right_cancel₀ h.hl.ne' (h.gc.symm.trans (h'.gc.trans (by rw [el]))),el⟩

private lemma Leg.cop {q a i l r z : ℤ} (h : Leg q a i l) (eq : q = i * l * (r * z)) :
    IsRelPrime r l := by
  have gc := h.gc
  have ea : a = i*l * l := by rw [h.eq]; ring
  rw [ea,eq,gcd_mul_left,← Int.abs_eq_normalize,abs_of_pos (mul_pos h.hi h.hl)] at gc
  have h1 : gcd l (r*z) = 1 := mul_left_cancel₀ (mul_pos h.hi h.hl).ne'
    (gc.trans (mul_one _).symm)
  intro e er el
  exact isUnit_iff_dvd_one.mpr (h1 ▸ dvd_gcd el (dvd_mul_of_dvd_left er z) : e ∣ (1:ℤ))

private lemma leg_of_cop {i l q z : ℤ} (hi : 0 < i) (hl : 0 < l)
    (eq : q = i * l * z) (h : IsRelPrime l z) : Leg q (i * l ^ 2) i l := by
  refine ⟨hi,hl,rfl,?_⟩
  rw [eq, show i * l ^ 2 = i * l * l by ring, gcd_scaled (mul_pos hi hl) h]

variable {s : Spine}

private lemma Good.legs (h : Good s) : Leg s.frame.q s.frame.a s.i s.l ∧
    Leg s.frame.q s.frame.b s.j s.m ∧ Leg s.frame.q s.frame.c s.k s.n := by
  have hr := h.cop.symm
  refine ⟨leg_of_cop (z := s.r * (s.j*s.m) * (s.k*s.n)) h.hi h.hl (by dsimp [Spine.frame]; ring) ?_,
    leg_of_cop (z := s.r * (s.i*s.l) * (s.k*s.n)) h.hj h.hm (by dsimp [Spine.frame]; ring) ?_,
    leg_of_cop (z := s.r * (s.i*s.l) * (s.j*s.m)) h.hk h.hn (by dsimp [Spine.frame]; ring) ?_⟩
  · exact (hr.of_mul_left_left.of_mul_left_left.mul_right h.ab.of_mul_left_right).mul_right
      h.ac.of_mul_left_right
  · exact (hr.of_mul_left_left.of_mul_left_right.mul_right h.ab.symm.of_mul_left_right).mul_right
      h.bc.of_mul_left_right
  · exact (hr.of_mul_left_right.mul_right h.ac.symm.of_mul_left_right).mul_right
      h.bc.symm.of_mul_left_right

private lemma rel_extend {i l j m : ℤ} (h : IsRelPrime (i * l) (j * m)) :
    IsRelPrime (i * l ^ 2) (j * m ^ 2) := by
  rw [sq,sq,← mul_assoc,← mul_assoc j]
  have h' := h.mul_left h.of_mul_left_right
  exact h'.mul_right h'.of_mul_right_right

lemma Good.valid (h : Good s) : Valid s.frame := by
  have ⟨hr,hi,hj,hk,hl,hm,hn,_,hab,hac,hbc⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_,rel_extend hab,rel_extend hac,rel_extend hbc⟩
  all_goals dsimp [Spine.frame]
  all_goals first | positivity | ring

private lemma frame_inj {s' : Spine} (h : Good s) (h' : Good s') (e : s.frame =
    s'.frame) : s = s' := by
  obtain ⟨a,b,c⟩ := h.legs
  rw [e] at a b c
  obtain ⟨ei,el⟩ := a.unique h'.legs.1
  obtain ⟨ej,em⟩ := b.unique h'.legs.2.1
  obtain ⟨ek,en⟩ := c.unique h'.legs.2.2
  refine Spine.ext ?_ ei ej ek el em en
  have eq := congrArg Frame.q e
  dsimp only [Spine.frame] at eq
  rw [ei,ej,ek,el,em,en] at eq
  exact mul_right_cancel₀ (mul_pos (mul_pos (mul_pos h'.hi h'.hl)
    (mul_pos h'.hj h'.hm)) (mul_pos h'.hk h'.hn)).ne' eq

private lemma frame_surj (h : Valid p) : ∃ s, Good s ∧ s.frame = p := by
  obtain ⟨i,l,u⟩ := leg_exists h.ha (by
    rw [h.key]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
  obtain ⟨j,m,v⟩ := leg_exists h.hb (by
    rw [h.key]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  obtain ⟨k,n,w⟩ := leg_exists h.hc (by
    rw [h.key]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
  have a : i*l ∣ p.a := u.gc ▸ gcd_dvd_left p.a p.q
  have b : j*m ∣ p.b := v.gc ▸ gcd_dvd_left p.b p.q
  have c : k*n ∣ p.c := w.gc ▸ gcd_dvd_left p.c p.q
  have ab := (h.ab.of_dvd_left a).of_dvd_right b
  have ac := (h.ac.of_dvd_left a).of_dvd_right c
  have bc := (h.bc.of_dvd_left b).of_dvd_right c
  have aq : i*l ∣ p.q := u.gc ▸ gcd_dvd_right p.a p.q
  have bq : j*m ∣ p.q := v.gc ▸ gcd_dvd_right p.b p.q
  have cq : k*n ∣ p.q := w.gc ▸ gcd_dvd_right p.c p.q
  obtain ⟨r,er⟩ := (ac.mul_left bc).mul_dvd (ab.mul_dvd aq bq) cq
  have hr := Int.pos_of_mul_pos_right (er ▸ h.hq : 0 < i*l*(j*m)*(k*n)*r)
    (mul_pos (mul_pos (mul_pos u.hi u.hl) (mul_pos v.hi v.hl)) (mul_pos w.hi w.hl))
  have co : IsRelPrime r (l*m*n) := by
    refine ((u.cop (z := j*m*(k*n)) ?_).mul_right (v.cop (z := i*l*(k*n)) ?_)).mul_right
      (w.cop (z := i*l*(j*m)) ?_)
    all_goals rw [er]; ring
  refine ⟨⟨r,i,j,k,l,m,n⟩,⟨hr,u.hi,v.hi,w.hi,u.hl,v.hl,w.hl,co,ab,ac,bc⟩,
    Frame.ext ?_ ?_ u.eq.symm v.eq.symm w.eq.symm⟩
  · dsimp [Spine.frame]; rw [er, mul_comm r]
  · apply mul_right_cancel₀ (mul_pos (mul_pos h.ha h.hb) h.hc).ne'
    dsimp [Spine.frame]
    rw [← h.key,er,u.eq,v.eq,w.eq]; ring

private lemma vect_inj {p' : Frame} {t' : Triple} (hp : Valid p) (hp' : Valid p')
    (f : Fiber B p t) (f' : Fiber B p' t') (e : vect p t = vect p' t') :
    (p,t) = (p',t') := by
  have ed : p.d = p'.d := by
    have h := congrArg (fun z : Vec => gcd (gcd (z 1) (z 2)) (z 3)) e
    change gcd (gcd (p.d * (p.a * t.u)) (p.d * (p.b * t.v))) (p.d * (p.c * t.w)) =
      gcd (gcd (p'.d * (p'.a * t'.u)) (p'.d * (p'.b * t'.v))) (p'.d * (p'.c * t'.w)) at h
    rwa [gcd_three hp.hd, gcd_three hp'.hd, prim_iff.mp (f.primitive hp),
      prim_iff.mp (f'.primitive hp'), mul_one, mul_one] at h
  have ea : p.a * t.u = p'.a * t'.u := mul_left_cancel₀ hp.hd.ne'
    (show p.d * (p.a * t.u) = p.d * (p'.a * t'.u) from
      (congrFun e 1).trans (congrArg (· * (p'.a * t'.u)) ed.symm))
  have eb : p.b * t.v = p'.b * t'.v := mul_left_cancel₀ hp.hd.ne'
    (show p.d * (p.b * t.v) = p.d * (p'.b * t'.v) from
      (congrFun e 2).trans (congrArg (· * (p'.b * t'.v)) ed.symm))
  have ec : p.c * t.w = p'.c * t'.w := mul_left_cancel₀ hp.hd.ne'
    (show p.d * (p.c * t.w) = p.d * (p'.c * t'.w) from
      (congrFun e 3).trans (congrArg (· * (p'.c * t'.w)) ed.symm))
  have eq : p.q = p'.q := by rw [← f.lin, ea, eb, ec, f'.lin]
  obtain ⟨ha,hb,hc⟩ := f.recover hp
  obtain ⟨ha',hb',hc'⟩ := f'.recover hp'
  rw [eq, ea, ha'] at ha
  rw [eq, eb, hb'] at hb
  rw [eq, ec, hc'] at hc
  have ep := Frame.ext eq ed ha.symm hb.symm hc.symm
  subst p'
  rw [Triple.ext (mul_left_cancel₀ hp.ha.ne' ea) (mul_left_cancel₀ hp.hb.ne' eb)
    (mul_left_cancel₀ hp.hc.ne' ec)]

private lemma split_frame {x y z q d T : ℤ} (hd : 0 < d) (hq : 0 < q)
    (hs : x + y + z = q) (hp : Prim x y z) (hc : IsRelPrime d T)
    (he : T * q ^ 2 = d * (x * y * z)) :
    ∃ a b c u v w : ℤ, Valid ⟨q,d,a,b,c⟩ ∧ x = a*u ∧ y = b*v ∧ z = c*w ∧
    T = u*v*w ∧ IsRelPrime a (v*w) ∧ IsRelPrime b (u*w) ∧ IsRelPrime c (u*v) := by
  obtain ⟨g, eg⟩ := hc.dvd_of_dvd_mul_left (show d ∣ T * q ^ 2 by rw [he]; exact dvd_mul_right _ _)
  have hg : 0 < g := Int.pos_of_mul_pos_right (eg ▸ pow_pos hq 2 : 0 < d*g) hd
  have hprod : x*y*z = g*T := by
    apply mul_left_cancel₀ hd.ne'
    rw [← he, eg]; ring
  obtain ⟨ab,c,hab,hc',hxy,hz,e⟩ := pos_split hg (show g ∣ x*y*z from ⟨T,hprod⟩)
  obtain ⟨a,b,ha,hb,hx,hy,e'⟩ := pos_split hab hxy
  rw [e, e'] at eg hprod
  have aq : a ∣ q^2 := by
    rw [eg]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have bq : b ∣ q^2 := by
    rw [eg]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have cq : c ∣ q^2 := by rw [eg]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have ay := offdiag hp hx hs aq
  have az := offdiag (x := x) (y := z) (z := y) (fun l l1 l2 l3 => hp l l1 l3 l2)
    hx (by rw [add_right_comm, hs]) aq
  have bx := offdiag (x := y) (y := x) (z := z) (fun l l1 l2 l3 => hp l l2 l1 l3)
    hy (by rw [add_comm y x, hs]) bq
  have bz := offdiag (x := y) (y := z) (z := x) (fun l l1 l2 l3 => hp l l3 l1 l2)
    hy (by rw [add_comm, ← add_assoc, hs]) bq
  have cx := offdiag (x := z) (y := x) (z := y) (fun l l1 l2 l3 => hp l l2 l3 l1)
    hz (by rw [add_assoc, add_comm z, hs]) cq
  have cy := offdiag (x := z) (y := y) (z := x) (fun l l1 l2 l3 => hp l l3 l2 l1)
    hz (by rw [add_comm z y, add_comm, ← add_assoc, hs]) cq
  have hv : Valid ⟨q,d,a,b,c⟩ := ⟨hq,hd,ha,hb,hc',eg,ay.of_dvd_right hy,az.of_dvd_right
      hz,bz.of_dvd_right hz⟩
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  obtain ⟨w,rfl⟩ := hz
  refine ⟨a,b,c,u,v,w,hv,rfl,rfl,rfl,?_,ay.of_mul_right_right.mul_right az.of_mul_right_right,
    bx.of_mul_right_right.mul_right bz.of_mul_right_right,
    cx.of_mul_right_right.mul_right cy.of_mul_right_right⟩
  apply mul_left_cancel₀ (mul_pos (mul_pos ha hb) hc').ne'
  rw [← hprod]; ring

private lemma vect_surj {X : Vec} (h : X ∈ positive B) :
    ∃ p t, Valid p ∧ Fiber B p t ∧ vect p t = X := by
  obtain ⟨⟨hprim,he,hn,ht⟩,hs⟩ := h
  let d := gcd (gcd (X 1) (X 2)) (X 3)
  have hd : 0 < d := gcd_pos (gcd_pos (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1).1).ne'
  have hx : d ∣ X 1 := (gcd_dvd_left _ _).trans (gcd_dvd_left _ _)
  have hy : d ∣ X 2 := (gcd_dvd_left _ _).trans (gcd_dvd_right _ _)
  have hz : d ∣ X 3 := gcd_dvd_right _ _
  have hc : IsRelPrime d (X 0) := by
    intro l hl h0
    apply hprim
    intro i; fin_cases i
    · exact h0
    · exact hl.trans hx
    · exact hl.trans hy
    · exact hl.trans hz
  obtain ⟨x,ex⟩ := hx
  obtain ⟨y,ey⟩ := hy
  obtain ⟨z,ez⟩ := hz
  have hp : Prim x y z := by
    apply prim_iff.mpr
    apply mul_left_cancel₀ hd.ne'
    rw [← gcd_three hd, ← ex, ← ey, ← ez, mul_one]
  rw [ex, ey, ez, ← mul_add, ← mul_add] at hs he
  have hq := Int.pos_of_mul_pos_right hs hd
  have he' : X 0 * (x + y + z)^2 = d * (x*y*z) := by
    apply mul_left_cancel₀ (pow_pos hd 2).ne'
    linear_combination he
  obtain ⟨a,b,c,u,v,w,hv,ha,hb,hc',he0,ca,cb,cc⟩ := split_frame hd hq rfl hp hc he'
  let p : Frame := ⟨x+y+z,d,a,b,c⟩
  let t : Triple := ⟨u,v,w⟩
  have eq : vect p t = X := by
    funext i; fin_cases i
    · exact he0.symm
    · exact (congrArg (d * ·) ha.symm).trans ex.symm
    · exact (congrArg (d * ·) hb.symm).trans ey.symm
    · exact (congrArg (d * ·) hc'.symm).trans ez.symm
  have h0 : X 0 ≠ 0 := fun e => hn (by rw [ex, ey, ez, ← he, e, zero_mul])
  exact ⟨p,t,hv,⟨show a*u + b*v + c*w = x+y+z by rw [← ha, ← hb, ← hc'],
    he0 ▸ h0, he0 ▸ hc, ca, cb, cc, by rw [eq]; exact ht⟩,eq⟩

theorem vect_bij (B : ℝ) : Set.BijOn (fun z : Frame × Triple => vect z.1 z.2)
    {z | Valid z.1 ∧ Fiber B z.1 z.2} (positive B) := by
  refine ⟨fun _ h => h.2.mem h.1, fun _ h _ k => vect_inj h.1 k.1 h.2 k.2, ?_⟩
  intro X h
  obtain ⟨p,t,hp,f,e⟩ := vect_surj h
  exact ⟨(p,t),⟨hp,f⟩,e⟩

private lemma neg_mem {x : Vec} (h : x ∈ points B) : -x ∈ points B := by
  obtain ⟨hp,he,hn,ht⟩ := h
  refine ⟨fun e he => hp e (fun i => dvd_neg.mp (he i)), ?_, ?_, ?_⟩
  · simp only [Pi.neg_apply]
    linear_combination -he
  · simpa using hn
  · simpa using ht

def orient (z : Bool × Vec) : Vec := if z.1 then z.2 else -z.2

lemma orient_bij (B : ℝ) : Set.BijOn orient (Set.univ ×ˢ positive B) (points B) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨b,x⟩ ⟨_,hx,h⟩
    cases b
    · exact neg_mem hx
    · exact hx
  · rintro ⟨b,x⟩ ⟨_,_,hx⟩ ⟨c,y⟩ ⟨_,_,hy⟩ h
    change 0 < x 1 + x 2 + x 3 at hx
    change 0 < y 1 + y 2 + y 3 at hy
    cases b <;> cases c <;> simp [orient] at h ⊢
    · exact h
    · subst y; simp only [Pi.neg_apply] at hy; omega
    · subst x; simp only [Pi.neg_apply] at hx; omega
    · exact h
  · intro x hx
    rcases lt_trichotomy 0 (x 1 + x 2 + x 3) with h|h|h
    · exact ⟨(true,x),⟨Set.mem_univ _,hx,h⟩,rfl⟩
    · exact False.elim (hx.2.2.1 (by rw [← hx.2.1, ← h]; simp))
    · have hn : 0 < (-x) 1 + (-x) 2 + (-x) 3 := by simp only [Pi.neg_apply]; omega
      exact ⟨(false,-x),⟨Set.mem_univ _,neg_mem hx,hn⟩,neg_neg x⟩

lemma lattice_bij (B : ℝ) : Set.BijOn (fun z : Spine × Triple => (z.1.frame,z.2)) (lattice B)
    {z | Valid z.1 ∧ Fiber B z.1 z.2} := by
  refine ⟨fun _ h => ⟨h.1.valid,h.2⟩, ?_, ?_⟩
  · intro x hx y hy e
    exact Prod.ext (frame_inj hx.1 hy.1 (congrArg Prod.fst e)) (congrArg (@Prod.snd Frame Triple) e)
  · rintro ⟨p,t⟩ ⟨h,f⟩
    obtain ⟨s,hs,e⟩ := frame_surj h
    change s.frame = p at e
    subst p
    exact ⟨(s,t), ⟨hs,f⟩, rfl⟩

open Finset in
private lemma separated_card {α : Type*} (S : Finset α) (f : α → ℝ) {L U D : ℝ}
    (hlu : L ≤ U) (hD : 0 ≤ D) (hb : ∀ x ∈ S, L ≤ f x ∧ f x ≤ U)
    (hs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → D ≤ |f x - f y|) :
    (S.card : ℝ) * D ≤ U - L + D := by
  classical
  induction S using Finset.strongInductionOn generalizing U with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · simp [h]; linarith
    obtain ⟨x,hx,hmax⟩ := Finset.exists_max_image S f h
    have hc : (S.card : ℝ) = ((S.erase x).card : ℝ) + 1 := by
      exact_mod_cast (card_erase_add_one hx).symm
    rw [hc]
    rcases (S.erase x).eq_empty_or_nonempty with h'|⟨y,hy⟩
    · simp [h']; linarith
    have top : ∀ z ∈ S.erase x, f z ≤ f x - D := by
      intro z hz
      obtain ⟨hn,hz⟩ := mem_erase.mp hz
      have ht := hs x hx z hz (Ne.symm hn)
      rw [abs_of_nonneg (sub_nonneg.mpr (hmax z hz))] at ht
      linarith
    have le := (hb y (mem_of_mem_erase hy)).1.trans (top y hy)
    have hi := ih _ (erase_ssubset hx) le (fun z hz => ⟨(hb z (mem_of_mem_erase hz)).1,
      top z hz⟩) (fun z hz w hw => hs z (mem_of_mem_erase hz) w (mem_of_mem_erase hw))
    linarith [(hb x hx).2]

abbrev Pair := ℤ × ℤ

def det (v w : Pair) := v.1 * w.2 - w.1 * v.2

structure Reduced (v : Pair) : Prop where
  num : 0 < v.1
  den : 0 < v.2
  cop : IsRelPrime v.1 v.2

private lemma Reduced.det_ne {v w : Pair} (hv : Reduced v) (hw : Reduced w) (hn : v ≠ w) :
    det v w ≠ 0 := by
  intro he
  have eq := sub_eq_zero.mp he
  have h₁ := hv.cop.dvd_of_dvd_mul_right (show v.1 ∣ w.1 * v.2
      by rw [← eq]; exact dvd_mul_right _ _)
  have h₂ := hw.cop.dvd_of_dvd_mul_right (show w.1 ∣ v.1 * w.2 by rw [eq]; exact dvd_mul_right _ _)
  have e := Int.dvd_antisymm hv.num.le hw.num.le h₁ h₂
  rw [e] at eq
  exact hn (Prod.ext e (mul_left_cancel₀ hw.num.ne' eq.symm))

structure Cong (a j k x y : ℤ) (v : Pair) : Prop where
  cop : IsRelPrime a (v.1 * v.2)
  res : a ∣ j * v.1 ^ 2 * x + k * v.2 ^ 2 * y

variable {a j k x y : ℤ} {v w z : Pair}

def label (a x : ℤ) (z v : Pair) := gcd a (x * det v z)

private lemma Cong.plus (hj : IsRelPrime a j) (hz : Cong a j k x y z) (hv : Cong a j k x y v) :
    a ∣ label a x z v * (v.1 * z.2 + z.1 * v.2) := by
  apply dvd_gcd_mul_of_dvd_mul
  apply hj.dvd_of_dvd_mul_left
  convert dvd_sub (dvd_mul_of_dvd_left hv.res (z.2 ^ 2))
    (dvd_mul_of_dvd_left hz.res (v.2 ^ 2)) using 1
  unfold det; ring

private lemma Cong.det_dvd (hj : IsRelPrime a j) (hz : Cong a j k x y z) (hv : Cong a j k x y v)
    (hw : Cong a j k x y w) (he : label a x z v = label a x z w) :
    a ∣ gcd a x * (2 * det v w) := by
  have dv : a ∣ (x * det v z) * (w.1 * z.2 + z.1 * w.2) := by
    apply (Cong.plus hj hz hw).trans
    rw [← he]; exact mul_dvd_mul_right (gcd_dvd_right _ _) _
  have dw : a ∣ (x * det w z) * (v.1 * z.2 + z.1 * v.2) := by
    apply (Cong.plus hj hz hv).trans
    rw [he]; exact mul_dvd_mul_right (gcd_dvd_right _ _) _
  apply dvd_gcd_mul_of_dvd_mul
  apply hz.cop.dvd_of_dvd_mul_left
  convert dvd_sub dv dw using 1
  unfold det; ring

open Finset

private lemma card_of_labels {α β : Type*} [DecidableEq β] {S : Finset α} {T : Finset β}
    {f : α → β} (hf : ∀ u ∈ S, f u ∈ T) (D C : ℝ)
    (h : ∀ b ∈ T, ((S.filter (fun v => f v = b)).card : ℝ) * D ≤ C) :
    (S.card : ℝ) * D ≤ (T.card : ℝ) * C := by
  have hb := Finset.sum_le_sum h
  simp only [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_fiberwise_of_maps_to hf] at hb
  simpa using hb

private lemma gap_det {M N : ℝ} (hN : 0 < N) {G : ℝ} (hg : 0 < G)
    (hv : 0 < (v.2 : ℝ)) (hw : 0 < (w.2 : ℝ)) (vN : (v.2 : ℝ) ≤ 2 * N) (wN : (w.2 : ℝ) ≤ 2 * N)
    (ha : M ≤ G * (2 * |(det v w : ℝ)|)) :
    M ≤ |8*G*N^2*v.1/v.2 - 8*G*N^2*w.1/w.2| := by
  rw [div_sub_div _ _ hv.ne' hw.ne', abs_div, abs_of_pos (mul_pos hv hw),
    le_div_iff₀ (mul_pos hv hw)]
  rw [show 8*G*N^2*(v.1:ℝ)*w.2 - (v.2:ℝ)*(8*G*N^2*w.1) = 8*G*N^2*(det v w : ℝ) by
      unfold det; push_cast; ring, abs_mul, abs_of_pos (by positivity : 0 < 8*G*N^2)]
  calc
    _ ≤ G * (2 * |(det v w : ℝ)|) * (2*N * (2*N)) := by gcongr
    _ = _ := by ring

/- Averaging over the two square factors. The determinant argument works for composite
moduli without a square-root count at prime powers. -/
private theorem square_congruence_bound {M N : ℝ} (hM : 0 < M) (hN : 0 < N)
    (ha : 0 < a) (hj : IsRelPrime a j) (S : Finset Pair)
    (h : ∀ v ∈ S, Reduced v ∧ (v.1 : ℝ) ≤ M ∧ N ≤ (v.2 : ℝ) ∧ (v.2 : ℝ) ≤ 2 * N ∧ Cong a j k x y
        v) :
    (S.card : ℝ) * a ≤ (a.natAbs.divisors.card : ℝ) * (8 * (↑(gcd a x) : ℝ) * M * N + a) := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hg : 0 < (↑(gcd a x) : ℝ) := by exact_mod_cast (gcd_pos ha.ne' : 0 < gcd a x)
  rcases S.eq_empty_or_nonempty with he|⟨z,hz⟩
  · rw [he,card_empty,Nat.cast_zero,zero_mul]; positivity
  let f := fun v : Pair => (label a x z v).natAbs
  have hf : ∀ v ∈ S, f v ∈ a.natAbs.divisors := fun v _ => Nat.mem_divisors.mpr
    ⟨Int.natAbs_dvd_natAbs.mpr (gcd_dvd_left _ _), Int.natAbs_ne_zero.mpr ha.ne'⟩
  apply card_of_labels hf
  intro l _
  let G := (↑(gcd a x) : ℝ)
  rw [← sub_zero (8 * G * M * N)]
  apply separated_card _ (fun v : Pair => 8*G*N^2*v.1/v.2) (by dsimp [G]; positivity) ha'.le
  · intro v hv
    obtain ⟨hr,hm,hn,_⟩ := h v (mem_filter.mp hv).1
    have hv' := hN.trans_le hn
    have h1 : 0 < (v.1:ℝ) := by exact_mod_cast hr.num
    refine ⟨by dsimp [G]; positivity, (div_le_iff₀ hv').mpr ?_⟩
    calc 8 * G * N^2 * v.1 ≤ 8 * G * N^2 * M := by dsimp [G]; gcongr
         _ = 8 * G * M * N * N := by ring
         _ ≤ _ := by dsimp [G]; gcongr
  · intro v hv w hw ne
    obtain ⟨hv,hv'⟩ := mem_filter.mp hv
    obtain ⟨hw,hw'⟩ := mem_filter.mp hw
    obtain ⟨rv,_,lv,uv,cv⟩ := h v hv
    obtain ⟨rw',_,lw,uw,cw⟩ := h w hw
    have he : label a x z v = label a x z w := by
      have hh : (label a x z v).natAbs = (label a x z w).natAbs := hv'.trans hw'.symm
      have h1 : 0 < label a x z v := gcd_pos ha.ne'
      have h2 : 0 < label a x z w := gcd_pos ha.ne'
      omega
    have hd := Cong.det_dvd hj (h z hz).2.2.2.2 cv cw he
    have hn := mul_ne_zero (gcd_pos (y := x) ha.ne').ne' (mul_ne_zero (by decide : (2:ℤ) ≠ 0)
      (rv.det_ne rw' ne))
    have hb := Int.le_of_dvd (abs_pos.mpr hn) ((dvd_abs _ _).mpr hd)
    rw [abs_mul, abs_mul, abs_of_pos (gcd_pos ha.ne'), abs_of_pos (by decide : (0:ℤ)<2)] at hb
    apply gap_det hN hg (hN.trans_le lv) (hN.trans_le lw) uv uw
    exact_mod_cast hb

noncomputable def window (X : ℝ) := (Finset.Icc (-⌊X⌋) ⌊X⌋).erase (0:ℤ)

lemma mem_window {X : ℝ} : x ∈ window X ↔ x ≠ 0 ∧ |(x:ℝ)| ≤ X := by
  rw [window, mem_erase, Finset.mem_Icc, ← Int.cast_abs, ← Int.le_floor, abs_le]

lemma window_card {X : ℝ} (hX : 0 ≤ X) : ((window X).card : ℝ) ≤ 2*X := by
  have hf := Int.floor_nonneg.mpr hX
  have h0 : (0:ℤ) ∈ Finset.Icc (-⌊X⌋) ⌊X⌋ := Finset.mem_Icc.mpr ⟨by omega,hf⟩
  have hc := Finset.card_erase_add_one h0
  rw [Int.card_Icc] at hc
  have h : ((window X).card : ℤ) = 2 * ⌊X⌋ := by unfold window; omega
  have h' : ((window X).card : ℝ) = 2 * ⌊X⌋ := by exact_mod_cast h
  rw [h']; gcongr; exact Int.floor_le _

lemma window_multiples {Y : ℝ} {g : ℤ} (hY : 0 ≤ Y) (hg : 0 < g) :
    (({y ∈ window Y | g ∣ y}).card : ℝ) * g ≤ 2*Y := by
  have hg' : 0 < (g:ℝ) := by exact_mod_cast hg
  have hsub : {y ∈ window Y | g ∣ y} ⊆ (window (Y/g)).image (g * ·) := by
    intro y hy
    obtain ⟨hw,z,rfl⟩ := mem_filter.mp hy
    obtain ⟨hn,hb⟩ := mem_window.mp hw
    refine mem_image.mpr ⟨z,mem_window.mpr ⟨(mul_ne_zero_iff.mp hn).2,?_⟩,rfl⟩
    rw [Int.cast_mul,abs_mul,abs_of_pos hg',mul_comm] at hb
    exact (le_div_iff₀ hg').mpr hb
  have hc := (card_le_card hsub).trans card_image_le
  have hc' : (({y ∈ window Y | g ∣ y}).card : ℝ) ≤ ((window (Y/g)).card : ℝ) := by exact_mod_cast hc
  apply (le_div_iff₀ hg').mp
  rw [mul_div_assoc]
  exact hc'.trans (window_card (by positivity))

private lemma Cong.dvd (hk : IsRelPrime a k) (hv : Cong a j k x y v) : gcd a x ∣ y := by
  have hc := hv.cop.of_mul_right_right
  have hr := (hk.mul_right (hc.mul_right hc)).of_dvd_left (gcd_dvd_left a x)
  apply hr.dvd_of_dvd_mul_left
  rw [← sq]
  exact (dvd_add_right (dvd_mul_of_dvd_right (gcd_dvd_right a x) (j*v.1^2))).mp
    ((gcd_dvd_left a x).trans hv.res)

open Classical in
noncomputable def short (a j k : ℤ) (X Y : ℝ) (v : Pair) :=
  ∑ x ∈ window X, ∑ y ∈ window Y, if Cong a j k x y v then (1:ℝ) else 0

/- For M, N > 0, X, Y ≥ 0 and a > 0 coprime to j and k, the sum of `short` over any set of
primitive positive pairs m ≤ M, N ≤ n ≤ 2N is at most 4 X Y τ(a) (8 M N / a + 1). -/
theorem short_average {M N X Y : ℝ} (hM : 0 < M) (hN : 0 < N) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (ha : 0 < a) (hj : IsRelPrime a j) (hk : IsRelPrime a k) (S : Finset Pair)
    (h : ∀ v ∈ S, Reduced v ∧ (v.1 : ℝ) ≤ M ∧ N ≤ (v.2 : ℝ) ∧ (v.2 : ℝ) ≤ 2 * N) :
    (∑ v ∈ S, short a j k X Y v) * a ≤
      4 * X * Y * a.natAbs.divisors.card * (8 * M * N + a) := by
  classical
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  let D : ℝ := a.natAbs.divisors.card
  have hd : 0 ≤ D := by unfold D; positivity
  let term (x y : ℤ) := (∑ v ∈ S, if Cong a j k x y v then (1:ℝ) else 0) * a
  have row (x : ℤ) : ∑ y ∈ window Y, term x y ≤ 2*Y * D * (8*M*N + a) := by
    let g := gcd a x
    have hg : 0 < g := gcd_pos ha.ne'
    have hg' : 0 < (g:ℝ) := by exact_mod_cast hg
    let T := {y ∈ window Y | g ∣ y}
    have he : ∑ y ∈ window Y, term x y = ∑ y ∈ T, term x y := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro y hy hn
      have hnd : ¬g ∣ y := fun hv => hn (mem_filter.mpr ⟨hy,hv⟩)
      have hf : ∀ v, ¬Cong a j k x y v := fun v hc => hnd (hc.dvd hk)
      simp [term, hf]
    rw [he]
    calc
      _ ≤ ∑ _y ∈ T, D * (8 * g * M * N + a) := by
        apply sum_le_sum
        intro y _
        dsimp [term]
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        apply square_congruence_bound (x := x) (y := y) (k := k) hM hN ha hj
        intro v hv
        obtain ⟨hv,hc⟩ := mem_filter.mp hv
        obtain ⟨r,p,q,s⟩ := h v hv
        exact ⟨r,p,q,s,hc⟩
      _ = D * (8 * M * N * (T.card * (g:ℝ)) + T.card * (a:ℝ)) := by
        rw [sum_const,nsmul_eq_mul]; ring
      _ ≤ D * (8 * M * N * (2*Y) + 2*Y*a) := by
        have htc : (T.card:ℝ) ≤ 2*Y := le_trans (by exact_mod_cast
          (show T.card ≤ (window Y).card from card_le_card (filter_subset _ _))) (window_card hY)
        have htg : (T.card:ℝ) * g ≤ 2*Y := window_multiples hY hg
        gcongr
      _ = _ := by ring
  unfold short
  rw [sum_comm, sum_mul]
  calc
    _ ≤ ∑ _x ∈ window X, 2*Y*D*(8*M*N + a) := by
      apply sum_le_sum
      intro x _
      rw [sum_comm, sum_mul]
      exact row x
    _ = (window X).card * (2*Y*D*(8*M*N + a)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (2*X) * (2*Y*D*(8*M*N + a)) := by gcongr; exact window_card hX
    _ = _ := by dsimp [D]; ring

end Descent

end MathlibExt.NumberTheory.D4CubicSurfaceManinCount.Internal

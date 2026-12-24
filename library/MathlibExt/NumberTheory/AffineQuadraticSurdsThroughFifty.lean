/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.ContinuedFractions.Computation.Basic
import Mathlib.Algebra.ContinuedFractions.Computation.Translations
import Mathlib.Algebra.ContinuedFractions.Translations
import Mathlib.Tactic

namespace MetaMathlibExt
namespace FriendlySurds
/-- **Indices of the 43 nonsquares** $D$ with $2\le D\le50$. -/
public abbrev I := Fin 43
/-- **The nonsquares** $2\le D\le50$, in increasing order and indexed by `I`. -/
public def rad : I → ℕ := ![2,3,5,6,7,8,10,11,12,13,14,15,17,18,19,20,21,22,23,24,26,27,28,29,
    30,31,32,33,34,35,37,38,39,40,41,42,43,44,45,46,47,48,50]
/-- **Stored preperiod** at `rad i`: the index from which the quotients repeat (the theorem
proves that it is the least such index). -/
public def first : I → ℕ := ![2,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,
    1,1,1,1,1,1,1,1,1,1,1]
/-- **Stored period** at `rad i` (the theorem proves that it is the least period from
`first i`). -/
public def period : I → ℕ := ![2,8,14,4,16,14,18,8,8,6,6,20,6,10,8,14,4,16,6,6,6,6,18,8,16,16,
    20,12,10,20,10,10,6,28,6,6,46,4,20,8,20,16,22]
private def root : I → ℤ := ![14,17,22,24,26,28,31,33,34,36,37,38,41,42,43,44,45,46,47,48,50,
    51,52,53,54,55,56,57,58,59,60,61,62,63,64,64,65,66,67,67,68,69,70]
private abbrev S := ℤ × ℤ × ℤ
private def orbit0 : Array S := #[(15,25,1),(10,4,6),(14,1,28),(14,4,7)]
private def orbit1 : Array S := #[(15,25,1),(10,8,3),(14,13,2),(12,12,2),(12,13,2),(14,8,3),
    (10,25,1),(15,3,10)]
private def orbit2 : Array S := #[(15,25,1),(10,16,2),(22,1,44),(22,16,2),(10,25,1),(15,11,3),
    (18,16,2),(14,19,1),
    (5,25,1),(20,4,10),(20,25,1),(5,19,1),(14,16,2),(18,11,3)]
private def orbit3 : Array S := #[(15,25,1),(10,20,1),(10,25,1),(15,15,2)]
private def orbit4 : Array S := #[(15,25,1),(10,24,1),(14,21,1),(7,31,1),(24,4,12),(24,31,1),
    (7,21,1),(14,24,1),
    (10,25,1),(15,19,2),(23,9,5),(22,24,2),(26,1,52),(26,24,2),(22,9,5),(23,19,2)]
private def orbit5 : Array S := #[(15,25,1),(10,28,1),(18,17,2),(16,32,1),(16,17,2),(18,28,1),
    (10,25,1),(15,23,1),
    (8,32,1),(24,7,7),(25,25,2),(25,7,7),(24,32,1),(8,23,1)]
private def orbit6 : Array S := #[(15,25,1),(10,36,1),(26,9,6),(28,24,2),(20,25,2),(30,4,15),
    (30,25,2),(20,24,2),
    (28,9,6),(26,36,1),(10,25,1),(15,31,1),(16,24,1),(8,39,1),(31,1,62),(31,39,1),
    (8,24,1),(16,31,1)]
private def orbit7 : Array S := #[(15,25,1),(10,40,1),(30,5,12),(30,40,1),(10,25,1),(15,35,1),
    (20,20,2),(20,35,1)]
private def orbit8 : Array S := #[(15,25,1),(10,44,1),(34,1,68),(34,44,1),(10,25,1),(15,39,1),
    (24,16,3),(24,39,1)]
private def orbit9 : Array S := #[(15,25,2),(35,3,23),(34,48,1),(14,23,2),(32,12,5),(28,43,1)]
private def orbit10 : Array S := #[(15,25,2),(35,7,10),(35,25,2),(15,47,1),(32,8,8),(32,47,1)]
private def orbit11 : Array S := #[(15,25,2),(35,11,6),(31,49,1),(18,24,2),(30,25,2),(20,44,
    1),(24,21,2),(18,56,1),
    (38,1,76),(38,56,1),(18,21,2),(24,44,1),(20,25,2),(30,24,2),(18,49,1),(31,11,6),
    (35,25,2),(15,51,1),(36,4,18),(36,51,1)]
private def orbit12 : Array S := #[(15,25,2),(35,19,4),(41,1,82),(41,19,4),(35,25,3),(40,4,
    20),(40,25,3)]
private def orbit13 : Array S := #[(15,25,2),(35,23,3),(34,28,2),(22,47,1),(25,25,2),(25,47,
    1),(22,28,2),(34,23,3),
    (35,25,3),(40,8,10),(40,25,3)]
private def orbit14 : Array S := #[(15,25,2),(35,27,2),(19,57,1),(38,8,10),(42,17,5),(43,3,
    28),(41,73,1),(32,12,6),
    (40,25,3)]
private def orbit15 : Array S := #[(15,25,2),(35,31,2),(27,41,1),(14,44,1),(30,25,2),(20,64,
    1),(44,1,88),(44,64,1),
    (20,25,2),(30,44,1),(14,41,1),(27,31,2),(35,25,3),(40,16,5),(40,25,3)]
private def orbit16 : Array S := #[(15,25,2),(35,35,2),(35,25,3),(40,20,4),(40,25,3)]
private def orbit17 : Array S := #[(15,25,2),(35,39,2),(43,9,9),(38,84,1),(46,1,92),(46,84,1),
    (38,9,9),(43,39,2),
    (35,25,3),(40,24,3),(32,49,1),(17,39,1),(22,44,1),(22,39,1),(17,49,1),(32,24,3),
    (40,25,3)]
private def orbit18 : Array S := #[(15,25,2),(35,43,1),(8,52,1),(44,7,13),(47,13,7),(44,28,3),
    (40,25,3)]
private def orbit19 : Array S := #[(15,25,2),(35,47,1),(12,48,1),(36,23,3),(33,57,1),(24,32,
    2),(40,25,3)]
private def orbit20 : Array S := #[(15,25,2),(35,55,1),(20,40,1),(20,55,1),(35,25,3),(40,40,
    2),(40,25,3)]
private def orbit21 : Array S := #[(15,25,2),(35,59,1),(24,36,2),(48,11,9),(51,9,11),(48,44,
    2),(40,25,3)]
private def orbit22 : Array S := #[(15,25,2),(35,63,1),(28,32,2),(36,47,1),(11,57,1),(46,12,
    8),(50,25,4),(50,12,8),
    (46,57,1),(11,47,1),(36,32,2),(28,63,1),(35,25,3),(40,48,1),(8,57,1),(49,7,14),
    (49,57,1),(8,48,1),(40,25,3)]
private def orbit23 : Array S := #[(15,25,2),(35,67,1),(32,28,3),(52,7,15),(53,13,8),(51,23,
    4),(41,53,1),(12,52,1),
    (40,25,3)]
private def orbit24 : Array S := #[(15,25,2),(35,71,1),(36,24,3),(36,71,1),(35,25,3),(40,56,
    1),(16,49,1),(33,39,2),
    (45,25,3),(30,84,1),(54,1,108),(54,84,1),(30,25,3),(45,39,2),(33,49,1),(16,56,1),
    (40,25,3)]
private def orbit25 : Array S := #[(15,25,2),(35,75,1),(40,20,4),(40,75,1),(35,25,3),(40,60,
    1),(20,45,1),(25,55,1),
    (30,40,2),(50,15,7),(55,5,22),(55,15,7),(50,40,2),(30,55,1),(25,45,1),(20,60,1),
    (40,25,3)]
private def orbit26 : Array S := #[(15,25,2),(35,79,1),(44,16,6),(52,31,3),(41,49,1),(8,64,1),
    (56,1,112),(56,64,1),
    (8,49,1),(41,31,3),(52,16,6),(44,79,1),(35,25,3),(40,64,1),(24,41,1),(17,71,1),
    (54,4,27),(54,71,1),(17,41,1),(24,64,1),(40,25,3)]
private def orbit27 : Array S := #[(15,25,2),(35,83,1),(48,12,8),(48,83,1),(35,25,3),(40,68,
    1),(28,37,2),(46,32,3),
    (50,25,4),(50,32,3),(46,37,2),(28,68,1),(40,25,3)]
private def orbit28 : Array S := #[(15,25,2),(35,87,1),(52,8,13),(52,87,1),(35,25,3),(40,72,
    1),(32,33,2),(34,68,1),
    (34,33,2),(32,72,1),(40,25,3)]
private def orbit29 : Array S := #[(15,25,2),(35,91,1),(56,4,28),(56,91,1),(35,25,3),(40,76,
    1),(36,29,3),(51,31,3),
    (42,56,1),(14,59,1),(45,25,4),(55,19,6),(59,1,118),(59,19,6),(55,25,4),(45,59,1),
    (14,56,1),(42,31,3),(51,29,3),(36,76,1),(40,25,3)]
private def orbit30 : Array S := #[(15,25,3),(60,4,30),(60,25,4),(40,84,1),(44,21,4),(40,100,
    1),(60,1,120),(60,100,1),
    (40,21,4),(44,84,1),(40,25,4)]
private def orbit31 : Array S := #[(15,25,3),(60,8,15),(60,25,4),(40,88,1),(48,17,6),(54,52,
    2),(50,25,4),(50,52,2),
    (54,17,6),(48,88,1),(40,25,4)]
private def orbit32 : Array S := #[(15,25,3),(60,12,10),(60,25,4),(40,92,1),(52,13,8),(52,92,
    1),(40,25,4)]
private def orbit33 : Array S := #[(15,25,3),(60,16,7),(52,81,1),(29,39,2),(49,41,2),(33,71,
    1),(38,36,2),(34,79,1),
    (45,25,4),(55,39,3),(62,4,31),(62,39,3),(55,25,4),(45,79,1),(34,36,2),(38,71,1),
    (33,41,2),(49,39,2),(29,81,1),(52,16,7),(60,25,4),(40,96,1),(56,9,13),(61,31,4),
    (63,1,126),(63,31,4),(61,9,13),(56,96,1),(40,25,4)]
private def orbit34 : Array S := #[(15,25,3),(60,20,6),(60,25,4),(40,100,1),(60,5,24),(60,100,
    1),(40,25,4)]
private def orbit35 : Array S := #[(15,25,3),(60,24,5),(60,25,4),(40,104,1),(64,1,128),(64,
    104,1),(40,25,4)]
private def orbit36 : Array S := #[(15,25,3),(60,28,4),(52,57,2),(62,8,15),(58,117,1),(59,7,
    17),(60,100,1),(40,27,3),
    (41,97,1),(56,12,10),(64,17,7),(55,75,1),(20,52,1),(32,63,1),(31,53,1),(22,72,1),
    (50,25,4),(50,72,1),(22,53,1),(31,63,1),(32,52,1),(20,75,1),(55,17,7),(64,12,10),
    (56,97,1),(41,27,3),(40,100,1),(60,7,17),(59,117,1),(58,8,15),(62,57,2),(52,28,4),
    (60,25,5),(65,3,43),(64,68,1),(4,63,1),(59,13,9),(58,72,1),(14,57,1),(43,43,2),
    (43,57,1),(14,72,1),(58,13,9),(59,63,1),(4,68,1),(64,3,43),(65,25,5)]
private def orbit37 : Array S := #[(15,25,3),(60,32,3),(36,97,1),(61,7,18),(65,25,5)]
private def orbit38 : Array S := #[(15,25,3),(60,36,3),(48,61,1),(13,71,1),(58,16,7),(54,99,
    1),(45,25,4),(55,59,2),
    (63,9,14),(63,59,2),(55,25,4),(45,99,1),(54,16,7),(58,71,1),(13,61,1),(48,36,3),
    (60,25,5),(65,11,12),(67,1,134),(67,11,12),(65,25,5)]
private def orbit39 : Array S := #[(15,25,3),(60,40,3),(60,25,5),(65,15,8),(55,105,1),(50,20,
    5),(50,105,1),(55,15,8),
    (65,25,5)]
private def orbit40 : Array S := #[(15,25,3),(60,44,2),(28,89,1),(61,11,11),(60,100,1),(40,31,
    3),(53,61,1),(8,76,1),
    (68,1,136),(68,76,1),(8,61,1),(53,31,3),(40,100,1),(60,11,11),(61,89,1),(28,44,2),
    (60,25,5),(65,19,7),(68,4,34),(68,19,7),(65,25,5)]
private def orbit41 : Array S := #[(15,25,3),(60,48,2),(36,73,1),(37,47,2),(57,33,3),(42,92,
    1),(50,25,4),(50,92,1),
    (42,33,3),(57,47,2),(37,73,1),(36,48,2),(60,25,5),(65,23,5),(50,100,1),(50,23,5),
    (65,25,5)]
private def orbit42 : Array S := #[(15,25,3),(60,56,2),(52,41,2),(30,100,1),(70,1,140),(70,
    100,1),(30,41,2),(52,56,2),
    (60,25,5),(65,31,4),(59,49,2),(39,71,1),(32,56,1),(24,79,1),(55,25,5),(70,4,35),
    (70,25,5),(55,79,1),(24,56,1),(32,71,1),(39,49,2),(59,31,4),(65,25,5)]
private def data (i : I) (j : ℕ) := ((#[orbit0,orbit1,orbit2,orbit3,orbit4,orbit5,orbit6,
    orbit7,orbit8,orbit9,orbit10,orbit11,
    orbit12,orbit13,orbit14,orbit15,orbit16,orbit17,orbit18,orbit19,orbit20,orbit21,
    orbit22,orbit23,orbit24,orbit25,orbit26,orbit27,orbit28,orbit29,orbit30,orbit31,
    orbit32,orbit33,orbit34,orbit35,orbit36,orbit37,orbit38,orbit39,orbit40,orbit41,
    orbit42]:Array (Array S))[i.val]!).getD j (0,0,0)
private def nxt (i : I) (j : ℕ) := if j+1<first i+period i then j+1 else first i
private def walk (i : I) : ℕ → ℕ
  | 0 => 0
  | n+1 => nxt i (walk i n)
private def word (i : I) (n : ℕ) := (data i (walk i n)).2.2
private def invariant (i : I) (j : ℕ) := let (u,v,a):=data i j
  let (w,z,_):=data i (nxt i j)
  0<v ∧ 0<z ∧ a*v≤u+root i ∧ u+root i+1≤(a+1)*v ∧ w=a*v-u ∧ v*z=100*(rad i:ℤ)-w^2
private instance invDec (i : I) (j : ℕ) : Decidable (invariant i j) := by
  unfold invariant; infer_instance
private lemma bounds (i : I) : 0<period i ∧ (data i 0).1=15 ∧ (data i 0).2.1=25 ∧
    0≤root i ∧ (root i)^2<100*(rad i:ℤ) ∧ 100*(rad i:ℤ)<(root i+1)^2 :=
  (by decide +kernel : ∀ i:I, 0<period i ∧ (data i 0).1=15 ∧ (data i 0).2.1=25 ∧
    0≤root i ∧ (root i)^2<100*(rad i:ℤ) ∧ 100*(rad i:ℤ)<(root i+1)^2) i
private lemma good (i : I) (j : Fin (first i + period i)) : invariant i j.val :=
  (by decide +kernel : ∀ (i:I) (j:Fin (first i+period i)), invariant i j.val) i j
private noncomputable def complete (i : I) : ℕ → ℝ
  | 0 => (3+2*Real.sqrt (rad i))/5
  | n+1 => 1/(complete i n-⌊complete i n⌋)
private noncomputable def quot (i : I) (n : ℕ) := ⌊complete i n⌋
private noncomputable def big (i : I) := 10*Real.sqrt (rad i)
private lemma bigSq (i : I) : (big i)^2=100*(rad i:ℝ) := by
  unfold big; rw [mul_pow,Real.sq_sqrt (by positivity)]; ring
private lemma rootBound (i : I) : (root i:ℝ)<big i ∧ big i<(root i:ℝ)+1 := by
  obtain ⟨_,_,_,hn,l,h⟩:=bounds i
  have b0 : 0≤big i := by unfold big; positivity
  have l' : (root i:ℝ)^2<100*(rad i:ℝ) := by exact_mod_cast l
  have h' : 100*(rad i:ℝ)<((root i:ℝ)+1)^2 := by exact_mod_cast h
  have r0 : 0≤(root i:ℝ) := by exact_mod_cast hn
  constructor
  · nlinarith [bigSq i,sq_nonneg (big i-root i)]
  · nlinarith [bigSq i,sq_nonneg (big i-((root i:ℝ)+1))]
private noncomputable def value (i : I) (j : ℕ) := ((data i j).1+big i)/(data i j).2.1
private lemma transition (i : I) (j : ℕ) (hj : j < first i + period i) :
    ⌊value i j⌋=(data i j).2.2 ∧ 1/(value i j-(data i j).2.2)=value i (nxt i j) := by
  obtain ⟨pv,pz,lo,hi,uw,vz⟩:=good i ⟨j,hj⟩
  let u:ℤ:=(data i j).1; let v:ℤ:=(data i j).2.1; let a:ℤ:=(data i j).2.2
  let w:ℤ:=(data i (nxt i j)).1; let z:ℤ:=(data i (nxt i j)).2.1
  change 0<v at pv; change 0<z at pz; change a*v≤u+root i at lo; change u+root i+1≤(a+1)*v at hi
  change w=a*v-u at uw; change v*z=100*(rad i:ℤ)-w^2 at vz
  have v0 : 0<(v:ℝ) := by exact_mod_cast pv
  have z0 : 0<(z:ℝ) := by exact_mod_cast pz
  have lo' : (a:ℝ)*v≤(u:ℝ)+root i := by exact_mod_cast lo
  have hi' : (u:ℝ)+root i+1≤((a:ℝ)+1)*v := by exact_mod_cast hi
  have e : (w:ℝ)=a*v-u := by exact_mod_cast uw
  have f : (v:ℝ)*z=100*(rad i:ℝ)-(w:ℝ)^2 := by exact_mod_cast vz
  have low : (a:ℝ)<((u:ℝ)+big i)/v := (lt_div_iff₀ v0).mpr (by linarith [(rootBound i).1])
  change ⌊((u:ℝ)+big i)/v⌋=a ∧ 1/(((u:ℝ)+big i)/v-a)=((w:ℝ)+big i)/z
  constructor
  · apply Int.floor_eq_iff.mpr; exact ⟨low.le,(div_lt_iff₀ v0).mpr (by linarith [(rootBound i).2])⟩
  · apply (div_eq_div_iff (sub_ne_zero.mpr low.ne') z0.ne').mpr
    field_simp [v0.ne']; rw [e] at f ⊢; linear_combination f-bigSq i
private lemma walkBound (i : I) (n : ℕ) : walk i n<first i+period i := by
  have p:0<period i := (bounds i).1; cases n with
  | zero => change 0<_; omega
  | succ n => unfold walk nxt; split <;> omega
private lemma interpret (i : I) (n : ℕ) : complete i n=value i (walk i n) := by
  induction n with
  | zero => unfold complete value walk big; rw [(bounds i).2.1,(bounds i).2.2.1]; norm_num; ring
  | succ n ih =>
    obtain ⟨a,b⟩:=transition i (walk i n) (walkBound i n)
    rw [complete,ih,a]; exact b
private lemma actual (i : I) (n : ℕ) : quot i n=word i n := by
  rw [quot,interpret]; exact (transition _ _ (walkBound i n)).1
private lemma returning (i : I) (n : ℕ) : quot i (first i+n+period i)=quot i
    (first i+n) := by
  have wk (k : ℕ) : walk i (first i+k+period i)=walk i (first i+k) := by
    induction k with
    | zero => simpa using (by decide +kernel : ∀ i:I, walk i (first i+period i)=walk i (first i)) i
    | succ k ih =>
      rw [show first i+(k+1)+period i=(first i+k+period i)+1 by omega]
      exact congrArg (nxt i) ih
  rw [actual,actual]; unfold word; rw [wk]
private lemma mismatch (i : I) (t : ℕ) (p : 0 < t) (h : t < period i) :
    ∃ j:Fin (period i), quot i (first i+j.val)≠quot i (first i+j.val+t) := by
  simp_rw [actual]
  exact (by decide +kernel : ∀ (i:I) (t:Fin (period i)),0<t.val → ∃ j:Fin (period i),
    word i (first i+j.val)≠word i (first i+j.val+t.val)) i ⟨t,h⟩ p
private lemma wordPos (i : I) (n : ℕ) : 1 ≤ word i n :=
  (by decide +kernel : ∀ (i:I) (j:Fin (first i+period i)), 1 ≤ (data i j.val).2.2) i
    ⟨walk i n, walkBound i n⟩
private lemma fract_ne (i : I) (n : ℕ) : Int.fract (complete i n) ≠ 0 := by
  intro h
  have e : quot i (n + 1) = 0 := by
    rw [quot, complete, show complete i n - ⌊complete i n⌋ = 0 from h]; simp
  have := wordPos i (n + 1); rw [← actual, e] at this; omega
open GenContFract in
private lemma streamEq (i : I) (n : ℕ) :
    IntFractPair.stream ((3 + 2 * Real.sqrt (rad i)) / 5) n =
      some (IntFractPair.of (complete i n)) := by
  induction n with
  | zero => exact IntFractPair.stream_zero _
  | succ n ih =>
    rw [IntFractPair.stream_succ_of_some ih (fract_ne i n)]
    congr 2
    change (Int.fract (complete i n))⁻¹ = 1 / (complete i n - ⌊complete i n⌋)
    rw [Int.fract, one_div]
/-- **The regular continued-fraction quotients** of $(3+2\sqrt D)/5$ for $D$ = `rad i`, read
from Mathlib's `GenContFract.of`: index $0$ is the integer part `h`, and index $n+1$ is the
$n$-th partial denominator (zero if the expansion stopped, which never happens here). -/
public noncomputable def quotient (i : I) : ℕ → ℝ
  | 0 => (GenContFract.of ((3 + 2 * Real.sqrt (rad i)) / 5)).h
  | n + 1 => ((GenContFract.of ((3 + 2 * Real.sqrt (rad i)) / 5)).partDens.get? n).getD 0
open GenContFract in
private lemma bridge (i : I) (n : ℕ) : quotient i n = (quot i n : ℝ) := by
  cases n with
  | zero => rw [quotient, of_h_eq_floor]; rfl
  | succ n =>
    rw [quotient, partDen_eq_s_b (get?_of_eq_some_of_succ_get?_intFractPair_stream
      (streamEq i (n + 1)))]
    rfl
/-- **Periodicity of the quotients**: from index `start` on, shifting by `shift` leaves every
quotient unchanged. -/
public def periodicAt (i : I) (start shift : ℕ) := ∀ n, start≤n → quotient i (n+shift)=quotient i n
private lemma periodicAt_iff (i : I) (start shift : ℕ) :
    periodicAt i start shift ↔ ∀ n, start≤n → quot i (n+shift)=quot i n := by
  simp only [periodicAt, bridge, Int.cast_inj]
private lemma starts (i : I) (r t : ℕ) (ht : 0 < t) (h : periodicAt i r t) : first i≤r := by
  rw [periodicAt_iff] at h
  by_contra! bad; let n:=first i-1; have rn:r≤n := by dsimp [n]; omega
  have a:=h n rn; have b:=h (n+period i) (by omega)
  have e:=returning i (n+t-first i)
  have z : first i+(n+t-first i)=n+t := by dsimp [n]; omega
  rw [z,show n+t+period i=n+period i+t by omega,b,a] at e
  have neq : word i n≠word i (n+period i) :=
    (by decide +kernel : ∀ i:I,0<first i → word i (first i-1)≠word i (first i-1+period i)) i
      (by omega)
  rw [actual,actual] at e; exact neq e.symm
/-- **The period lengths that occur**, in increasing order. -/
public def lengths : Fin 13 → ℕ := ![2,4,6,8,10,12,14,16,18,20,22,28,46]
/-- **How often each length in `lengths` occurs** among the 43 nonsquares. -/
public def frequencies : Fin 13 → ℕ := ![1,3,10,6,4,1,3,5,2,5,1,1,1]
end FriendlySurds
open FriendlySurds

/-- **First repetitions of the continued fractions of shifted square roots.**
For each nonsquare $D$ with $2\le D\le50$ take the regular continued fraction of
$(3+2\sqrt D)/5$, as computed by Mathlib's `GenContFract.of` (see `quotient`). Its least
preperiod is two for $D=2$, zero for the eleven nonsquares
from 3 to 15, and one for the 31 nonsquares from 17 to 50. The least periods
$2,4,6,8,10,12,14,16,18,20,22,28,46$ occur respectively $1,3,10,6,4,1,3,5,2,5,1,1,1$
times. Only $D=43$ has the longest period, 46.

Source: The underlying problem is posed as an exercise in Joseph H. Silverman,
  *A Friendly Introduction to Number Theory*, 4th edition, online supplement,
[ch. 48, exercise 48.6(b), p. 440](https://www.math.brown.edu/johsilve/frintonlinechapters.pdf#page=31). -/
public theorem first_repetitions_of_the_continued_fractions_of_shifted_square_roots :
    (∀ d:Fin 51, (2≤d.val ∧ d.val.sqrt^2≠d.val) ↔ ∃ i,rad i=d.val) ∧
    (∀ i:I, periodicAt i (first i) (period i) ∧ 0<period i ∧
      (∀ r t:ℕ, 0<t → periodicAt i r t → first i≤r) ∧
      (∀ t:ℕ, 0<t → periodicAt i (first i) t → period i≤t)) ∧
    (∀ i:I, first i=(if rad i=2 then 2 else if rad i≤15 then 0 else 1)) ∧
    (∀ j:Fin 3, (Finset.univ.filter (fun i:I => first i=j.val)).card=(![11,31,1]:Fin 3 → ℕ) j) ∧
    (∀ j:Fin 13, (Finset.univ.filter (fun i:I => period i=lengths j)).card=frequencies j) ∧
    (∀ i:I, period i≤46 ∧ (period i=46 ↔ rad i=43)) := by
  refine ⟨by decide +kernel,?_,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel⟩
  intro i; refine ⟨?_,(bounds i).1,starts i,?_⟩
  · rw [periodicAt_iff]
    intro n h; obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le h; exact returning i k
  · intro t ht hp; rw [periodicAt_iff] at hp; by_contra! h; obtain ⟨j,e⟩:=mismatch i t ht h
    exact e (hp _ (by omega)).symm
end MetaMathlibExt

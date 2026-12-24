/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic

/-! # Reusing one event forest for pinned two-head dispatch at all higher speeds -/

@[expose] public section
namespace HeadSpeed
open Finset

/-- **Two observations can share one head if its speed covers their displacement.**
A request supplies an integer clock and an integer tape address. Initial and terminal head
positions are free and a head may wait. The tested speed is a nonnegative integer, with no
minimum speed or motion parity imposed.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape positions and motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape motion. The timed event comparison is local. Defined here. -/
def fits {I : Type*} (t x : I → ℤ) (v : ℕ) (i j : I) := |x i-x j| ≤ (v:ℤ)*|t i-t j|

/-- **The retained comparisons form a forest of event pairs.**
Reading the list backwards, each listed pair admits a cut separating its endpoints while
all later listed pairs remain on their own side. Equivalently its ends were in different
components before that edge was added. Isolated events do not require dummy edges.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape positions and motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies named tape observations. The event-comparison forest is local. Defined here. -/
def forest {I : Type*} : List (I × I) → Prop
  | [] => True
  | e::w => (∃ c : I → Bool, (∀ p ∈ w, c p.1 = c p.2) ∧ c e.1 ≠ c e.2) ∧ forest w

private def keep {I : Type*} (cost : I × I → ℕ) (v : ℕ) (s : Finset (I × I)) (c : I → Bool) :=
  ∀ e ∈ s, v < cost e → c e.1 = c e.2

private theorem compress {I : Type*} [DecidableEq I] (cost : I × I → ℕ) (S : Finset (I × I)) :
    ∃ w : List (I × I), w.toFinset ⊆ S ∧ forest w ∧
      ∀ v c, keep cost v S c ↔ keep cost v w.toFinset c := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases full : S.Nonempty
    · obtain ⟨e,he,minimal⟩:=exists_min_image S cost full
      obtain ⟨w,sub,good,eq⟩:=ih (S.erase e) (erase_ssubset he)
      by_cases cut : ∃ c : I → Bool, (∀ p ∈ w, c p.1 = c p.2) ∧ c e.1 ≠ c e.2
      · refine ⟨e::w,?_,⟨cut,good⟩,?_⟩
        · simpa using insert_subset he (sub.trans (erase_subset ..))
        · intro v c; constructor
          · intro all p hp; have inS : p ∈ S := by
              rcases List.mem_cons.mp (List.mem_toFinset.mp hp) with rfl|h
              · exact he
              · exact (mem_erase.mp (sub (List.mem_toFinset.mpr h))).2
            exact all p inS
          · intro all p hp high; by_cases pe : p=e
            · subst p; exact all e (by simp) high
            · apply (eq v c).mpr (fun q h vq => all q (by simp [List.mem_toFinset.mp h]) vq) p
                (mem_erase.mpr ⟨pe,hp⟩) high
      · refine ⟨w,sub.trans (erase_subset ..),good,?_⟩; intro v c; rw [←eq]; constructor
        · intro yes p hp; exact yes _ (mem_erase.mp hp).2
        · intro rest p hp hi; by_cases pe : p=e
          · subst p; by_contra ne; apply cut; refine ⟨c,?_,ne⟩
            intro q h; have m:=(sub (List.mem_toFinset.mpr h))
            exact rest _ m (hi.trans_le (minimal _ (mem_erase.mp m).2))
          · exact rest p (mem_erase.mpr ⟨pe,hp⟩) hi
    · rw [not_nonempty_iff_eq_empty.mp full]; exact ⟨[],by simp,True.intro,fun _ _ => Iff.rfl⟩

private theorem budget {I : Type*} (t x : I → ℤ) (ht : Function.Injective t) (i j : I) :
    ∃ v, fits t x v i j := by
  by_cases eq : i=j
  · subst j; exact ⟨0,by simp [fits]⟩
  · have d : 1 ≤ |t i-t j| := by have z:=abs_pos.mpr (sub_ne_zero.mpr (ht.ne eq)); omega
    refine ⟨(x i-x j).natAbs,?_⟩; unfold fits
    rw [Int.natCast_natAbs]
    nlinarith [abs_nonneg (x i-x j),
      mul_nonneg (abs_nonneg (x i-x j)) (show 0 ≤ |t i-t j|-1 by omega)]

private theorem spread {I : Type*} [Finite I] (t x : I → ℤ) (v : ℕ) (c : I → Bool)
    (ok : ∀ i j, c i = c j → fits t x v i j) :
    ∃ g : Bool → ℤ → ℤ, (∀ b s u, |g b s-g b u| ≤ (v:ℤ)*|s-u|) ∧ ∀ i, g (c i) (t i)=x i := by
  classical
  let _ := Fintype.ofFinite I
  let S:=fun b => univ.filter (fun i => c i=b)
  let f:=fun s i => x i-(v:ℤ)*|s-t i|
  let g:=fun b s => if h : (S b).Nonempty then (S b).sup' h (f s) else 0
  have lower b s i (mem : i∈S b) : f s i ≤ g b s := by
    simp [g,show (S b).Nonempty from ⟨i,mem⟩,le_sup' _ mem]
  have lip b s u : g b s ≤ g b u+(v:ℤ)*|s-u| := by
    by_cases h : (S b).Nonempty
    · rw [show g b s=(S b).sup' h (f s) by simp [g,h]]; apply sup'_le; intro i hi
      have dist : |u-t i| ≤ |s-t i|+|s-u| := by
        have q:=abs_add_le (u-s) (s-t i); rw [sub_add_sub_cancel,abs_sub_comm u s] at q; linarith
      have delta:=mul_le_mul_of_nonneg_left dist (Nat.cast_nonneg v : (0:ℤ) ≤ v)
      have z:=lower b u i hi; dsimp only [f] at z ⊢; nlinarith only [z,delta]
    · simp only [g,h,↓reduceDIte,zero_add]; positivity
  refine ⟨g,?_,?_⟩
  · intro b s u; have a:=lip b s u; have d:=lip b u s; rw [abs_sub_comm u s] at d
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro i; have h : (S (c i)).Nonempty := ⟨i,by simp [S]⟩
    apply le_antisymm
    · rw [show g (c i) (t i)=(S (c i)).sup' h (f (t i)) by simp [g,h]]; apply sup'_le; intro j hj
      have a:=ok j i (mem_filter.mp hj).2; unfold fits at a; rw [abs_sub_comm (t j) (t i)] at a
      dsimp only [f]; have qr:=(abs_le.mp a).2; omega
    · simpa only [f,sub_self,abs_zero,mul_zero,sub_zero] using lower (c i) (t i) i (by simp [S])

/-- **One comparison forest handles every faster dispatch and every partial head labeling.**
A finite roster of tape requests has distinct integer times and integer addresses. Two heads
may start freely and wait. At a supplied baseline integer speed a given assignment of events
to heads is feasible. Fix a faster or equal speed and any partial prescribed head labels.
A pair of integer-time trajectories at that speed serves every event with its prescribed
head whenever one is specified exactly when the baseline labels can be corrected by flips
constant on every retained forest edge that still violates the new speed. The same forest
of baseline conflicts works for every such speed and prescribed label choice, including
disconnected loads.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape positions and motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape motion. The uniform dispatch compression is local. Proved here. -/
theorem schedules {I : Type*} [Finite I] (t x : I → ℤ) (ht : Function.Injective t)
    (b : ℕ) (ref : I → Bool) (legal : ∀ i j, ref i = ref j → fits t x b i j) :
    ∃ w : List (I × I), forest w ∧ (∀ p ∈ w, ¬ fits t x b p.1 p.2) ∧
      ∀ v ≥ b, ∀ prescribed : I → Option Bool,
        (∃ (c : I → Bool) (g : Bool → ℤ → ℤ), (∀ i z, prescribed i=some z → c i=z) ∧
          (∀ z s u, |g z s-g z u| ≤ (v:ℤ)*|s-u|) ∧ ∀ i, g (c i) (t i)=x i) ↔
        ∃ flip : I → Bool, (∀ i z, prescribed i=some z → xor (ref i) (flip i)=z) ∧
          ∀ p ∈ w, ¬ fits t x v p.1 p.2 → flip p.1=flip p.2 := by
  classical
  let _ := Fintype.ofFinite I
  let cost:=fun p : I × I => Nat.find (budget t x ht p.1 p.2)
  have eq p v : cost p ≤ v ↔ fits t x v p.1 p.2 := by
    constructor
    · intro le; have z:=Nat.find_spec (budget t x ht p.1 p.2)
      exact le_trans z (mul_le_mul_of_nonneg_right (by exact_mod_cast le) (abs_nonneg _))
    · intro yes; exact Nat.find_min' (budget t x ht p.1 p.2) yes
  let S:=univ.filter (fun p => b < cost p)
  obtain ⟨w,sub,ok,match'⟩:=compress cost S
  have base p (inS : p ∈ S) : ref p.1≠ref p.2 := fun same =>
    (not_le_of_gt (mem_filter.mp inS).2) ((eq p b).mpr (legal _ _ same))
  refine ⟨w,ok,fun p hp q =>
    (not_le_of_gt (mem_filter.mp (sub (List.mem_toFinset.mpr hp))).2) ((eq p b).mpr q),?_⟩
  intro v le prescribed; constructor
  · rintro ⟨c,g,pins,speed,visits⟩; refine ⟨fun i => xor (ref i) (c i),?_,?_⟩
    · intro i z e; rw [←pins _ _ e]; change xor (ref i) (xor (ref i) (c i)) = c i
      cases ref i <;> cases c i <;> rfl
    · intro p hp fast; have ne:=base p (sub (List.mem_toFinset.mpr hp))
      have nc : c p.1≠c p.2 := by
        intro e; apply fast; unfold fits; rw [←visits p.1,←visits p.2,e]; exact speed ..
      change xor (ref p.1) (c p.1)=xor (ref p.2) (c p.2)
      revert ne nc; cases ref p.1 <;> cases ref p.2 <;> cases c p.1 <;> cases c p.2 <;> decide
  · rintro ⟨flip,pins,agree⟩; let c:=fun i => xor (ref i) (flip i)
    have intact:= (match' v flip).mpr (fun p hp big =>
      agree p (List.mem_toFinset.mp hp) (fun fit => (not_le_of_gt big) ((eq p v).mpr fit)))
    have safe i j (same : c i = c j) : fits t x v i j := by
      by_contra fail; have high : v < cost (i,j) := lt_of_not_ge (fun h => fail ((eq _ v).mp h))
      have inS : (i,j)∈S := mem_filter.mpr ⟨mem_univ _,le.trans_lt high⟩
      have nf:=intact (i,j) inS high; have ne:=base _ inS
      change flip i=flip j at nf; change ref i≠ref j at ne
      dsimp only [c] at same; rw [nf] at same; revert same ne
      cases ref i <;> cases ref j <;> cases flip j <;> decide
    obtain ⟨g,r,vv⟩:=spread t x v c safe; exact ⟨c,g,pins,r,vv⟩


private def clock (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => clock d i + d i

/-- **Two tape addresses realize arbitrary successive head-conflict thresholds in a speed band.**
Fix a positive baseline integer speed and assign each neighboring pair in an arbitrary run of
events an integer threshold strictly above the baseline and at most twice it. There are
strictly increasing integer event times and positions alternating between two tape addresses.
At any speed at least the baseline, a pair in time order conflicts exactly when it is a
neighboring pair and the speed is below its assigned threshold. Every finite prefix is an
actual two-head workload: one baseline head can stay at each address. Thus a chain of pinned
constraints need not shorten merely because all the requests lie on a line.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape positions and motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape positions. The speed-filtration realization is local. Proved here. -/
theorem pathBand (b : ℕ) (pos : 0 < b) (w : ℕ → ℕ) (band : ∀ i, b < w i ∧ w i ≤ 2 * b) :
    ∃ (H : ℕ) (t : ℕ → ℤ), 0 < H ∧ StrictMono t ∧ ∀ i j, i < j → ∀ v ≥ b,
      let x := fun m : ℕ => if m%2=0 then (0:ℤ) else H
      fits t x v i j ↔ j≠i+1 ∨ w i ≤ v := by
  let H:=Nat.factorial (2*b); have hp : 0 < H := Nat.factorial_pos _
  let d:=fun i => H / w i
  have times i : w i*d i=H :=
    Nat.mul_div_cancel' (Nat.dvd_factorial (pos.trans (band i).1) (band i).2)
  have dp i : 0 < d i := by
    by_contra! zero; have z:=times i; rw [show d i=0 by omega,Nat.mul_zero] at z; omega
  have mono : StrictMono (clock d) := by
    apply strictMono_nat_of_lt_succ; intro i; exact Nat.lt_add_of_pos_right (dp i)
  refine ⟨H,fun i => (clock d i:ℤ),hp,fun i j e =>
    (show (clock d i : ℤ) < clock d j by exact_mod_cast mono e),?_⟩
  intro i j ij v vb x; have ord:=mono ij
  have neg : ((clock d i:ℤ) - clock d j) ≤ 0 := sub_nonpos.mpr (by exact_mod_cast ord.le)
  unfold fits; rw [abs_of_nonpos neg]; by_cases adj : j=i+1
  · subst j; have jump : |x i-x (i+1)|=(H:ℤ) := by
      dsimp only [x]; split_ifs <;> first | omega | simp
    rw [jump,clock,Nat.cast_add]; have h:=(times i); have p:=dp i
    have eq : (w i:ℤ)*d i=H := by exact_mod_cast h
    rw [←eq,show -((clock d i:ℤ)-(clock d i+d i))=d i by ring]; simp [p]
  · have left : i+2 ≤ j := by omega
    have dur:=mono.monotone left; change clock d i+d i+d (i+1) ≤ clock d j at dur
    have g i : H ≤ 2*b*d i := (times i) ▸ Nat.mul_le_mul_right (d i) (band i).2
    have lo : H ≤ v*(d i+d (i+1)) := by
      have u:=g i; have z:=g (i+1); have q:=Nat.mul_le_mul_right (d i+d (i+1)) vb
      nlinarith
    have dist : |x i-x j| ≤ H := by dsimp only [x]; split_ifs <;> simp
    have z : ((d i+d (i+1):ℕ):ℤ) ≤ -((clock d i:ℤ)-clock d j) := by omega
    have a:=mul_le_mul_of_nonneg_left z (Nat.cast_nonneg v : (0:ℤ)≤v)
    have first : (H : ℤ) ≤ v*((d i+d (i+1):ℕ):ℤ) := by exact_mod_cast lo
    exact ⟨fun _ => Or.inl adj,fun _ => dist.trans (first.trans a)⟩

end HeadSpeed

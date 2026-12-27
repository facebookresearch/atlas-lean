/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Identifying a priority law from simultaneous first choices -/

@[expose] public section
namespace MenuBatch
open Finset Equiv

private noncomputable def mass {Ω : Type*} [Fintype Ω] (w : Ω → ℚ) (P : Ω → Prop) : ℚ := by
  classical exact ∑ x, if P x then w x else 0

/-- **A batch observes the joint winners of menus on one shared draw of a ranking.**
An outcome is a permutation sending each named alternative to its zero-based rank. For every
listed query the nominated pivot must beat all alternatives in its opponent set. Adding the
pivot to that set as a rival makes the event impossible; an empty opponent set is automatic.
The joint mass sums the weights of rankings satisfying every comparison, without resampling
between queries. Signed weights are allowed algebraically; a probability law is a special case.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies randomized trials.
The shared-menu observation is local. Defined here. -/
noncomputable def reading {n k : ℕ} (w : Perm (Fin n) → ℚ) (p : Fin k → Fin n)
    (S : Fin k → Finset (Fin n)) : ℚ := by
  classical exact ∑ r, if ∀ i x, x ∈ S i → r (p i) < r x then w r else 0

private theorem sieve {Ω J : Type*} [Fintype Ω] (w : Ω → ℚ) (P : Ω → Prop)
    (bad : J → Ω → Prop) (K : Finset J)
    (obs : ∀ T ⊆ K, mass w (fun r => P r ∧ ∀ j ∈ T, bad j r) = 0) :
    mass w (fun r => P r ∧ ∀ j ∈ K, ¬bad j r) = 0 := by
  classical
  induction K using Finset.induction_on generalizing P with
  | empty => simpa [mass] using obs ∅ (by simp)
  | @insert a K fresh ih =>
    have base := ih P (fun T sub => obs T (sub.trans (subset_insert ..)))
    have plus := ih (fun r => P r ∧ bad a r) (fun T sub => by
      have e:=obs (insert a T) (insert_subset_insert _ sub)
      convert e using 1; congr 1; funext r; simp [and_assoc])
    have sum : mass w (fun r => P r ∧ ∀ j ∈ insert a K, ¬bad j r) +
        mass w (fun r => (P r ∧ bad a r) ∧ ∀ j ∈ K, ¬bad j r) =
        mass w (fun r => P r ∧ ∀ j ∈ K, ¬bad j r) := by
      unfold mass; rw [←sum_add_distrib]; apply sum_congr rfl; intro r _
      by_cases b : bad a r <;> by_cases q : P r <;> by_cases rest : ∀ j ∈ K, ¬bad j r <;>
        simp [b,q,rest]
    linarith

private theorem ascending {n : ℕ} (r : Perm (Fin n))
    (ok : ∀ i j : Fin n, j.val = i.val + 1 → r i < r j) : ∀ i, r i = i := by
  classical
  have mono : StrictMono r := by cases n with
    | zero => intro i; exact Fin.elim0 i
    | succ n => apply Fin.strictMono_iff_lt_succ.mpr; exact fun i => ok _ _ rfl
  intro i; by_contra ne
  have a:=sum_lt_sum (s:=univ) (fun j _ => (show j.val ≤ (r j).val from mono.le_apply))
    ⟨i,mem_univ i,(show i.val < (r i).val from lt_of_le_of_ne mono.le_apply
        (fun eq => ne (Fin.ext eq.symm)))⟩
  rw [Equiv.sum_comp r Fin.val] at a; omega

/-- **Half as many shared winners as names determine an arbitrary ranking law.**
On $n$ named alternatives, with $n$ at least six, two rational weight tables on strict rankings
are observed only through joint answers to a batch of $\lfloor n/2\rfloor$ menus on the same
draw. It suffices that the two tables give the same mass for every proposed batch of winners
where each winner is compared to at most two opponents. Then every individual ranking has
the same weight in both tables. Singleton menus may pad shorter lists; no independence among
winners or symmetry of the ranking law is assumed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies randomized outputs.
The shared batch identification bound is local. Proved here. -/
theorem identify (n : ℕ) (large : 6 ≤ n) (u v : Perm (Fin n) → ℚ)
    (obs : ∀ (p : Fin (n / 2) → Fin n) (S : Fin (n / 2) → Finset (Fin n)),
      (∀ j, (S j).card ≤ 2) → reading u p S = reading v p S) : u = v := by
  classical
  have npos : 0 < n := lt_of_lt_of_le (by decide : 0 < 6) large
  funext target; let k:=n / 2; let w:=fun r => u r - v r
  let odd:=fun j : Fin k => (⟨2 * j.val + 1,by dsimp only [k] at *; omega⟩ : Fin n)
  let left:=fun j : Fin k => (⟨2 * j.val,by dsimp only [k] at *; omega⟩ : Fin n)
  let right:=fun (j : Fin k) (lt : 2 * j.val + 2 < n) => (⟨2 * j.val + 2,lt⟩ : Fin n)
  let pivot:=fun j => target.symm (odd j)
  let next:=fun j : Fin k =>
    if h : 2 * j.val + 2 < n then ({target.symm (right j h)} : Finset (Fin n)) else ∅
  let P:=fun r : Perm (Fin n) => ∀ j x, x ∈ next j → r (pivot j) < r x
  let L:=fun j r => (r : Perm (Fin n)) (pivot j) < r (target.symm (left j))
  have test (T : Finset (Fin k)) : mass w (fun r => P r ∧ ∀ j ∈ T, L j r) = 0 := by
    let S:=fun j => next j ∪ (if j ∈ T then {target.symm (left j)} else ∅)
    have cap j : (S j).card ≤ 2 := by
      dsimp only [S,next,right]; split_ifs <;> first | exact card_le_two | simp
    have cond (r : Perm (Fin n)) : (∀ j x, x ∈ S j → r (pivot j) < r x) ↔ P r ∧ ∀ j ∈ T,L j r := by
      dsimp only [S,P,L]; simp only [mem_union,or_imp,forall_and]; constructor
      · rintro ⟨a,b⟩; exact ⟨a,fun j h => b _ _ (by simp [h])⟩
      · rintro ⟨a,b⟩; refine ⟨a,fun j x h => ?_⟩; by_cases q : j ∈ T
        · have eq : x = target.symm (left j) := by simpa [q] using h
          subst x; exact b _ q
        · simp [q] at h
    have use (z : Perm (Fin n) → ℚ) :
        reading z pivot S = mass z (fun r => P r ∧ ∀ j ∈ T,L j r) := by
      unfold reading mass; apply sum_congr rfl; intro r _
      by_cases y : P r ∧ ∀ j ∈ T,L j r
      · rw [ite_eq_left ((cond r).mpr y),ite_eq_left y]
      · rw [ite_eq_right (fun x => y ((cond r).mp x)),ite_eq_right y]
    have eq:=(use u).symm.trans ((obs pivot S cap).trans (use v))
    let testP := fun r => P r ∧ ∀ j ∈ T,L j r
    change mass u testP = mass v testP at eq
    change mass (fun r => u r - v r) testP = 0
    have subtract : mass (fun r => u r - v r) testP = mass u testP - mass v testP := by
      unfold mass; rw [←sum_sub_distrib]; apply sum_congr rfl; intro r _
      by_cases h : testP r <;> simp [h]
    rw [subtract,eq,sub_self]
  have isolate (r : Perm (Fin n)) : (P r ∧ ∀ j ∈ univ, ¬L j r) ↔ r = target := by
    constructor
    · rintro ⟨pos,neg⟩; let h:=target.symm.trans r
      have fix:=ascending h (by
        intro i j succ; by_cases even : i.val % 2 = 0
        · let t : Fin k := ⟨i.val / 2,by dsimp only [k]; omega⟩
          have l : left t = i := Fin.ext (by dsimp [left,t]; omega)
          have p : odd t = j := Fin.ext (by dsimp [odd,t]; omega)
          have a:=neg t (mem_univ _)
          change ¬r (target.symm (odd t)) < r (target.symm (left t)) at a
          rw [l,p] at a; exact lt_of_le_of_ne (le_of_not_gt a) (fun eq => by
            have e:=target.symm.injective (r.injective eq); omega)
        · let t : Fin k := ⟨i.val / 2,by dsimp only [k]; omega⟩
          have p : odd t = i := Fin.ext (by dsimp [odd,t]; omega)
          have need : 2 * t.val + 2 < n := by dsimp [t]; omega
          have z : right t need = j := Fin.ext (by dsimp [right,t]; omega)
          have a:=pos t (target.symm j) (by simp [next,need,z])
          change r (target.symm (odd t)) < _ at a
          rwa [p] at a)
      apply Perm.ext; intro i; simpa [h] using fix (target i)
    · intro eq; subst r; constructor
      · intro j x hx; dsimp only [next] at hx; split_ifs at hx with h
        · obtain rfl:=mem_singleton.mp hx; simp [pivot,odd,right,Fin.lt_def]
        · simp at hx
      · intro j _; change ¬target (target.symm (odd j)) < target (target.symm (left j))
        rw [target.apply_symm_apply,target.apply_symm_apply]
        change ¬2 * j.val + 1 < 2 * j.val; omega
  have eq:=sieve w P L univ (fun T _ => test T); unfold mass at eq; simp_rw [isolate] at eq
  simpa [w,sub_eq_zero] using eq


private def turn {n : ℕ} (S : Finset ℕ) (i : Fin n) : Fin n :=
  if h : i.val / 2 ∈ S ∧ 2 * (i.val / 2) + 1 < n then
    if even : i.val % 2 = 0 then ⟨i.val + 1,by omega⟩ else ⟨i.val - 1,by omega⟩
  else i

private theorem block {n : ℕ} (S : Finset ℕ) (i : Fin n) : (turn S i).val / 2 = i.val / 2 := by
  unfold turn; split_ifs <;> dsimp <;> omega

private theorem twice {n : ℕ} (S : Finset ℕ) (i : Fin n) : turn S (turn S i) = i := by
  have quot:=block S i; apply Fin.ext
  unfold turn at *; split_ifs at * <;> dsimp at * <;> grind

private def permute {n : ℕ} (S : Finset ℕ) : Perm (Fin n) := ⟨turn S,turn S,twice S,twice S⟩
private def toggle (j : ℕ) (S : Finset ℕ) := if j ∈ S then S.erase j else insert j S

private theorem flipFlip (j : ℕ) (S : Finset ℕ) : toggle j (toggle j S) = S := by
  by_cases h : j ∈ S <;> simp [toggle,h]

private theorem flipParity (j : ℕ) (S : Finset ℕ) : (toggle j S).card % 2 = 1 - S.card % 2 := by
  by_cases h : j ∈ S
  · have nz:=card_pos.mpr ⟨j,h⟩; simp only [toggle,h,↓reduceIte,card_erase_of_mem h]; omega
  · simp only [toggle,h,↓reduceIte,card_insert_of_notMem h]; omega

private theorem swapSums {n : ℕ} {j : ℕ} (live : j < n / 2)
    (P : Perm (Fin n) → Prop) [DecidablePred P]
    (same : ∀ S, P (permute (toggle j S)) ↔ P (permute S)) :
    (∑ S ∈ (range (n / 2)).powerset, if S.card % 2 = 0 ∧ P (permute S) then (1:ℚ) else 0)=
      ∑ S ∈ (range (n / 2)).powerset, if S.card % 2 = 1 ∧ P (permute S) then 1 else 0 := by
  classical
  have kept (S : Finset ℕ) (s : S ⊆ range (n / 2)) : toggle j S ⊆ range (n / 2) := by
    unfold toggle; split_ifs <;> first
      | exact (erase_subset ..).trans s
      | exact insert_subset (mem_range.mpr live) s
  apply sum_bij (fun S _ => toggle j S) (fun S h => mem_powerset.mpr (kept S (mem_powerset.mp h)))
    (fun A _ B _ eq => by simpa only [flipFlip] using congrArg (toggle j) eq)
    (fun S h => ⟨toggle j S,mem_powerset.mpr (kept S (mem_powerset.mp h)),flipFlip j S⟩)
  intro S _; have eq := same S; have par := flipParity j S
  split_ifs with l r r <;> first
    | rfl
    | exfalso; rcases l with ⟨a,b⟩; exact r ⟨by omega,eq.mpr b⟩
    | exfalso; rcases r with ⟨a,b⟩; exact l ⟨by omega,eq.mp b⟩

private theorem relevant {n : ℕ} (S : Finset ℕ) (j : ℕ) (a b : Fin n) (away : a.val / 2 ≠ j) :
    permute (toggle j S) a < permute (toggle j S) b ↔ permute S a < permute S b := by
  have loc (i : Fin n) (miss : i.val / 2 ≠ j) : turn (toggle j S) i = turn S i := by
    by_cases has : j ∈ S <;> simp [turn,toggle,has,miss]
  change turn _ a < turn _ b ↔ turn _ a < turn _ b; rw [loc a away]
  by_cases bAway : b.val / 2 ≠ j; · rw [loc b bAway]
  have ha:=block S a; have hb:=block S b; have hc:=block (toggle j S) b
  change (turn S a).val < _ ↔ (turn S a).val < _; omega

private noncomputable def law (n z : ℕ) (r : Perm (Fin n)) : ℚ := by
  classical exact ∑ S ∈ (range (n / 2)).powerset, if S.card % 2 = z ∧ permute S = r then 1 else 0

private theorem push (n z : ℕ) (P : Perm (Fin n) → Prop) [DecidablePred P] :
    mass (law n z) P = ∑ S ∈ (range (n / 2)).powerset,
      if S.card % 2 = z ∧ P (permute S) then (1:ℚ) else 0 := by
  classical
  unfold mass law
  calc
    _ = ∑ r, ∑ S ∈ (range (n / 2)).powerset,
        if P r ∧ S.card % 2 = z ∧ permute S = r then (1:ℚ) else 0 :=
      by
      apply sum_congr rfl; intro r _; by_cases h : P r <;> simp [h]
    _ = _ := by
      rw [sum_comm]; apply sum_congr rfl; intro S _
      rw [sum_eq_single_of_mem (permute S) (mem_univ _)]; · split_ifs <;> simp_all
      intro b _ ne; split_ifs <;> simp_all

/-- **Smaller shared batches cannot detect the parity of adjacent-pair orientations.**
There are at least six named alternatives. For any batch width strictly below half the number
of names rounded down, two different probability laws on their strict rankings have identical
joint answers on every batch of that width. Menus may overlap, have any sizes, or nominate the
same winner repeatedly. All menus see one hidden draw. The two laws are nonnegative rational
weights of total one, not rescalings of the same unnormalized data.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies randomized trials.
The sharp shared-batch obstruction is local. Proved here. -/
theorem blind (n : ℕ) (large : 6 ≤ n) (m : ℕ) (few : m < n / 2) :
    ∃ u v : Perm (Fin n) → ℚ, (∀ r, 0 ≤ u r ∧ 0 ≤ v r) ∧ (∑ r, u r) = 1 ∧ (∑ r, v r) = 1 ∧
      u ≠ v ∧ ∀ (p : Fin m → Fin n) S, reading u p S = reading v p S := by
  classical
  let Z:=∑ r, law n 0 r
  have eq : ∑ r, law n 1 r = Z := by
    have cm:=swapSums (n:=n) (j:=0) (by omega) (fun _ => True) (by simp)
    have a:=push n 0 (fun _ => True); have b:=push n 1 (fun _ => True)
    simpa [mass,Z] using b.trans (cm.symm.trans a.symm)
  have nonnegative (z r) : 0 ≤ law n z r := sum_nonneg (fun S _ => by split_ifs <;> norm_num)
  have one : 0 < law n 0 1 := by
    have e : permute (n:=n) ∅=1 := by apply Perm.ext; intro i; simp [permute,turn]
    apply sum_pos'; · exact fun S _ => by split_ifs <;> norm_num
    exact ⟨∅,by simp,by simp [e]⟩
  have zero : law n 1 1 = 0 := by
    apply sum_eq_zero; intro S sub; split_ifs with ands
    · have ne : S.Nonempty := card_pos.mp (by have z:=ands.1; omega)
      obtain ⟨j,hj⟩:=ne; have lt:=mem_range.mp ((mem_powerset.mp sub) hj)
      let a : Fin n:=⟨2 * j,by omega⟩; have fix:=congrArg (fun r : Perm (Fin n) => (r a).val) ands.2
      have q : a.val / 2 = j := by dsimp [a]; omega
      have bound : 2 * j + 1 < n := by omega
      simp [permute,turn,a,q,hj,bound] at fix
    · rfl
  have zp : 0 < Z := lt_of_lt_of_le one (single_le_sum (fun r _ => nonnegative 0 r) (mem_univ 1))
  refine ⟨fun r => law n 0 r / Z,fun r => law n 1 r / Z,
    fun r => ⟨div_nonneg (nonnegative ..) zp.le,div_nonneg (nonnegative ..) zp.le⟩,
    by rw [←sum_div]; exact div_self zp.ne',by rw [←sum_div,eq]; exact div_self zp.ne',?_,?_⟩
  · intro same; have diff:=congrFun same 1
    simp only [zero,zero_div,div_eq_zero_iff,zp.ne',or_false] at diff; exact one.ne' diff
  · intro p S; let K:= (univ : Finset (Fin m)).image (fun i => (p i).val / 2)
    have missing : ∃ j ∈ range (n / 2),j ∉ K := by
      by_contra! h; have le:=card_le_card (show range (n / 2) ⊆ K from h)
      have ku : K.card ≤ m := by
        simpa only [K,card_univ,Fintype.card_fin] using
          (card_image_le (s:=univ) (f:=fun i : Fin m => (p i).val / 2))
      rw [card_range] at le; omega
    obtain ⟨j,hj,off⟩:=missing; let P:=fun r : Perm (Fin n) => ∀ i x, x ∈ S i → r (p i) < r x
    have preserved B : P (permute (toggle j B)) ↔ P (permute B) := by
      have each i x := relevant B j (p i) x (show (p i).val / 2 ≠ j from
        fun eq => off (eq ▸ mem_image_of_mem _ (mem_univ i)))
      exact ⟨fun h i x s => (each i x).mp (h i x s),fun h i x s => (each i x).mpr (h i x s)⟩
    have cm:=(push n 0 P).trans ((swapSums (mem_range.mp hj) P preserved).trans (push n 1 P).symm)
    have norm (z : ℕ) : reading (fun r => law n z r / Z) p S = mass (law n z) P / Z := by
      unfold reading mass; rw [sum_div]; apply sum_congr rfl; intro r _
      change (if P r then _ else _) = _; split_ifs <;> simp_all
    rw [norm,norm,cm]

end MenuBatch

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset
open scoped BigOperators

/-- **The accumulated prediction error of a reveal order charges each label until completion.**
For $f$ on the Boolean cube $\{0,1\}^n$ with Walsh coefficients $c_S$, let $P_B f$ keep the Walsh
terms with labels $S \subseteq B$, let $\mathrm{err}(B)$ be the uniform mean of $(f - P_B f)^2$, and
let $E(B,i)$ be the sum of $c_S^2$ over labels $S \ni i$ with $S \setminus \{i\} \subseteq B$. Then:
for any masks $u_1, \dots, u_m$,
$\sum_t \mathrm{err}(u_t) = \sum_S \#\{t : S \not\subseteq u_t\}\, c_S^2$;
for $i \notin B$, $\mathrm{err}(B) - \mathrm{err}(B \cup \{i\}) = E(B,i)$; and for $i, j \notin B$,
the two-step cost of adding $i$ then $j$ to $B$, summing the error after each insertion, minus that
of adding $j$ then $i$, is $E(B,j) - E(B,i)$. For schedules, start from mask $B$ and
order each element of $R$ once, paying the current error before each insertion (so the empty
schedule costs $0$). For nonempty $R$, some $i \in R$ attains the optimum: the optimal cost from $B$
on $R$ is $\mathrm{err}(B)$ plus the optimal cost from $B \cup \{i\}$ on $R \setminus \{i\}$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.17, p. 237, asks for the martingale differences under
sequential coordinate revelation. The integrated squared prediction cost for an arbitrary reveal
order, its exact representation by frequency completion times, the optimum-continuation
recurrence, and the local swap cost between two prospective observations are proved here. -/
theorem cube_reveal_order_cost {n : ℕ} (f : BoolCube n → ℝ) :
    let c := boolFourierCoeff n f
    let P := fun (B : Finset (Fin n)) x => ∑ S∈B.powerset,c S*cubeChi n S x
    let err := fun B => 𝔼 x,(f x-P B x)^2
    let E := fun (B : Finset (Fin n)) i => ∑ S : Finset (Fin n) with i∈S ∧ S.erase i ⊆ B,c S^2
    let path : List (Fin n) → Finset (Fin n) → ℝ := List.rec (fun _ => 0)
      (fun i _ k B => err B+k (insert i B))
    let opt := fun B R t => IsLeast {v : ℝ |
      ∃ l : List (Fin n),l.Nodup ∧ l.toFinset=R ∧ path l B=v} t
    (∀ (m : ℕ) (u : Fin m → Finset (Fin n)),(∑ t,err (u t))=
      ∑ S : Finset (Fin n),((univ.filter (fun t => ¬S⊆u t)).card:ℝ)*c S^2) ∧
      (∀ B i,i∉B → err B-err (insert i B)=E B i) ∧
      (∀ B i j,i∉B → j∉B → err (insert i B)+err (insert j (insert i B))-
        (err (insert j B)+err (insert i (insert j B)))=E B j-E B i) ∧
      ∀ B R,R.Nonempty → ∃ i∈R,∃ t,opt (insert i B) (R.erase i) t ∧ opt B R (err B+t) := by
  classical
  intro c P err E path opt
  have coeff B S : boolFourierCoeff n (P B) S=if S⊆B then c S else 0 := by
    have eq x : P B x=∑ T : Finset (Fin n),(if T⊆B then c T else 0)*cubeChi n T x := by
      dsimp only [P]; simp_rw [ite_mul,zero_mul]; rw [←sum_filter]; congr 1; ext; simp
    rw [funext eq,boolFourierCoeff_sum_mul_cubeChi]
  have loss B : err B=∑ S : Finset (Fin n),if S⊆B then 0 else c S^2 := by
    dsimp only [err]; rw [expect_sq_eq_sum_boolFourierCoeff_sq]
    simp_rw [boolFourierCoeff_sub,coeff]
    apply sum_congr rfl; intro S _; by_cases sub : S⊆B <;> simp [sub,c]
  have gain B i (ne : i∉B) : err B-err (insert i B)=E B i := by
    rw [loss,loss,←sum_sub_distrib]; dsimp only [E]; rw [sum_filter]; apply sum_congr rfl; intro S _
    by_cases mem : i∈S
    · have notSub : ¬S⊆B := fun h => ne (h mem)
      have part : S⊆insert i B ↔ S.erase i⊆B := by
        constructor
        · intro sub j hj
          exact (mem_insert.mp (sub (mem_of_mem_erase hj))).resolve_left (ne_of_mem_erase hj)
        · intro sub j hj; by_cases eq : j=i
          · exact mem_insert.mpr (Or.inl eq)
          · exact mem_insert_of_mem (sub (mem_erase.mpr ⟨eq,hj⟩))
      by_cases v : S.erase i⊆B <;> simp [mem,notSub,part,v]
    · have eq : S⊆insert i B ↔ S⊆B := by
        constructor
        · exact fun sub j hj => (mem_insert.mp (sub hj)).resolve_left (fun e => mem (e ▸ hj))
        · exact fun sub => sub.trans (subset_insert ..)
      by_cases v : S⊆B <;> simp [eq,v,mem]
  refine ⟨?_,gain,?_,?_⟩
  · intro m u; simp_rw [loss]; rw [sum_comm]; apply sum_congr rfl; intro S _
    have eq t : (if S⊆u t then 0 else c S^2)=if ¬S⊆u t then c S^2 else 0 := by
      by_cases e : S⊆u t <;> simp [e]
    simp_rw [eq]; rw [←sum_filter,sum_const,nsmul_eq_mul]
  · intro B i j ni nj; rw [insert_comm j i]; linarith only [gain B i ni,gain B j nj]
  · intro B R ne; let words := R.toList.permutations.toFinset
    have valid l : l∈words ↔ l.Nodup ∧ l.toFinset=R := by
      dsimp only [words]; rw [List.mem_toFinset,List.mem_permutations]
      constructor
      · intro perm; exact ⟨perm.nodup_iff.mpr R.nodup_toList,by ext i; simpa using perm.mem_iff⟩
      · rintro ⟨nod,eq⟩; apply (List.perm_ext_iff_of_nodup nod R.nodup_toList).mpr
        intro i; simpa using Finset.ext_iff.mp eq i
    have nw : words.Nonempty := ⟨R.toList,(valid _).mpr ⟨R.nodup_toList,R.toList_toFinset⟩⟩
    obtain ⟨l,hl,least⟩ := exists_min_image words (fun l => path l B) nw
    obtain ⟨nod,eq⟩ := (valid l).mp hl
    cases l with
    | nil => simp at eq; exact (ne.ne_empty eq.symm).elim
    | cons i l =>
      have r : R=insert i l.toFinset := by simpa using eq.symm
      have tail := List.nodup_cons.mp nod
      have rest : R.erase i=l.toFinset := by rw [r,erase_insert (by simpa using tail.1)]
      refine ⟨i,r ▸ mem_insert_self ..,path l (insert i B),?_,?_⟩
      · refine ⟨⟨l,tail.2,rest.symm,rfl⟩,?_⟩; rintro _ ⟨w,nodW,setW,rfl⟩
        have okW : i::w ∈ words := (valid _).mpr ⟨List.nodup_cons.mpr ⟨by
          intro h; have z : i∈w.toFinset := List.mem_toFinset.mpr h
          rw [setW] at z; exact notMem_erase _ _ z,nodW⟩,by
          simp [setW,insert_erase (r ▸ mem_insert_self ..)]⟩
        exact le_of_add_le_add_left (least (i::w) okW : err B+_≤err B+_)
      · refine ⟨⟨i::l,nod,eq,rfl⟩,?_⟩
        rintro y ⟨w,nw,sw,hy⟩; rw [←hy]; exact least w ((valid w).mpr ⟨nw,sw⟩)

end BooleanCube

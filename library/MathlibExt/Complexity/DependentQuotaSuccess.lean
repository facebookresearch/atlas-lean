/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

private def models {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ) (k : ℕ) :=
  ∃ W : Finset I → ℝ,(∀ s,0≤W s) ∧ (∑ s,W s)=1 ∧ (∀ i,(∑ s with i∈s,W s)=p i) ∧ ∀ s,s.card<k → W s=0

private lemma combine {I : Type*} [Fintype I] [DecidableEq I] {p q : I → ℝ} {k : ℕ}
    (u : models p k) (v : models q k) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    models (fun i => t*p i+(1-t)*q i) k := by
  classical
  obtain ⟨P,np,mp,ap,sp⟩ := u; obtain ⟨Q,nq,mq,aq,sq⟩ := v
  refine ⟨fun s => t*P s+(1-t)*Q s,fun s => add_nonneg (mul_nonneg ht.1 (np s))
    (mul_nonneg (sub_nonneg.mpr ht.2) (nq s)),?_,?_,?_⟩
  · simp_rw [sum_add_distrib,←mul_sum,mp,mq]; ring
  · intro i; simp only [sum_add_distrib,←mul_sum,ap,aq]
  · intro s h; simp [sp s h,sq s h]

private lemma attain {I : Type*} [Fintype I] [DecidableEq I] (x : I → ℝ) (k : ℕ)
    (unit : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (enough : (k : ℝ) ≤ ∑ i, x i) : models x k := by
  classical
  let frac := fun (x : I → ℝ) => univ.filter (fun i => x i≠0 ∧ x i≠1)
  induction size : (frac x).card using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    let A := univ.filter (fun i => x i=1)
    have fixed (s : Finset I) (h : k≤s.card) : models (fun i => if i∈s then 1 else 0) k := by
      refine ⟨fun v => if s=v then 1 else 0,fun v => by dsimp only; split <;> norm_num,by simp,?_,
        ?_⟩
      · intro i; simp
      · intro v hv; exact ite_eq_right (fun e => by subst v; omega)
    by_cases has : (frac x).Nonempty
    · obtain ⟨i,mi⟩ := has; obtain ⟨nz,no⟩ := (mem_filter.mp mi).2
      by_cases two : ∃ j∈frac x,j≠i
      · obtain ⟨j,mj,ne⟩ := two; obtain ⟨zj,oj⟩ := (mem_filter.mp mj).2
        let a := min (1-x i) (x j); let b := min (x i) (1-x j)
        have pa : 0<a := lt_min (sub_pos.mpr ((unit i).2.lt_of_ne no)) ((unit j).1.lt_of_ne
          (Ne.symm zj))
        have pb : 0<b := lt_min ((unit i).1.lt_of_ne (Ne.symm nz)) (sub_pos.mpr ((unit
          j).2.lt_of_ne oj))
        let d := fun t (s : I) => x s+(if s=i then t else 0)-(if s=j then t else 0)
        have ok t (lo : -b≤t) (hi : t≤a) : ∀ s,d t s∈Set.Icc (0:ℝ) 1 := by
          intro s; dsimp only [d]; by_cases m : s=i
          · subst s; simp only [ite_true,ite_eq_right ne.symm,sub_zero]; constructor <;>
              linarith only [lo,hi,min_le_left (x i) (1-x j),min_le_left (1-x i) (x j)]
          · by_cases e : s=j
            · subst s; simp only [ite_eq_right ne,ite_true,add_zero]; constructor <;>
                linarith only [lo,hi,min_le_right (x i) (1-x j),min_le_right (1-x i) (x j)]
            · simpa [d,m,e] using unit s
        have sum t : (∑ s,d t s)=∑ s,x s := by simp [d,sum_sub_distrib,sum_add_distrib]
        have sub t : frac (d t)⊆frac x := by
          intro s h; by_cases m : s=i; · exact m ▸ mi
          by_cases e : s=j; · exact e ▸ mj
          simpa [frac,d,m,e] using h
        have shrink t (e : d t i=0 ∨ d t i=1 ∨ d t j=0 ∨ d t j=1) : (frac (d t)).card<n := by
          rw [←size]; apply card_lt_card; apply ssubset_of_subset_of_ne (sub t); intro eq
          have a := (mem_filter.mp (eq ▸ mi : i∈frac (d t))).2
          have b := (mem_filter.mp (eq ▸ mj : j∈frac (d t))).2; tauto
        have ea : (frac (d a)).card<n := by
          apply shrink
          simp only [a,d,ite_true,ite_eq_right ne,ite_eq_right ne.symm,sub_zero,add_zero]
          rcases min_cases (1-x i) (x j) with h|h <;> rw [h.1] <;> ring_nf <;> tauto
        have eb : (frac (d (-b))).card<n := by
          apply shrink
          simp only [b,d,ite_true,ite_eq_right ne,ite_eq_right ne.symm,sub_zero,add_zero]
          rcases min_cases (x i) (1-x j) with h|h <;> rw [h.1] <;> ring_nf <;> tauto
        have den := add_pos pa pb; let t := b/(a+b)
        have ht : t∈Set.Icc (0:ℝ) 1 := ⟨div_nonneg pb.le den.le,
          (div_le_one den).mpr (by linarith only [pa])⟩
        have v := combine (ih _ ea _ (ok a (by linarith only [pa,
          pb]) le_rfl) ((sum a).symm ▸ enough) rfl)
          (ih _ eb _ (ok (-b) le_rfl (by linarith only [pa,pb])) ((sum (-b)).symm ▸ enough) rfl) ht
        convert v using 1; funext s; dsimp only [d,t]; split_ifs <;> field_simp [den.ne'] <;> ring
      · have one s (h : s≠i) : x s=0 ∨ x s=1 := by
          by_contra! e; exact two ⟨s,mem_filter.mpr ⟨mem_univ _,e⟩,h⟩
        have ai : i∉A := by simp [A,no]
        have formula s : x s=(if s∈A then 1 else 0)+(if i=s then x i else 0) := by
          by_cases e : i=s; · subst s; simp [ai]
          rcases one s (Ne.symm e) with h|h <;> simp [A,e,h]
        have e : (∑ s,x s)=(A.card:ℝ)+x i := by
          conv_lhs => arg 2; ext s; rw [formula s]
          simp [sum_add_distrib]
        have h : k≤A.card := by
          rw [e] at enough; by_contra! lt; have ge : (A.card:ℝ)+1≤k := by exact_mod_cast lt
          linarith only [ge,enough,((unit i).2.lt_of_ne no)]
        have v := combine (fixed (insert i A) (h.trans (card_le_card (subset_insert ..)))) (fixed A
          h) (unit i)
        convert v using 1; funext s; rw [formula s]
        by_cases e : s=i <;> by_cases m : s∈A <;> simp [e,m,ai,Ne.symm]
    · have id s : x s=(if s∈A then 1 else 0) := by
        have z : x s=0 ∨ x s=1 := by by_contra! e; exact has ⟨s,mem_filter.mpr ⟨mem_univ _,e⟩⟩
        rcases z with e|e <;> simp [A,e]
      have h := enough; simp_rw [id] at h; simp only [sum_boole,filter_mem_eq_inter,univ_inter] at h
      exact (funext id) ▸ fixed A (by exact_mod_cast h)

/-- **A capped sum of marginals gives the sharp success probability of a quota.**
Prescribe the one-probability $p_i$ of each of finitely many possibly dependent bits and
fix a nonnegative quota $k$. For $0\le t\le1$ some joint law reaches at least $k$ successes
with probability at least $t$ exactly when $\sum_i\min(p_i,t)\ge kt$. In particular the
largest feasible $t$ is attained, including with zero or unit marginals and unattainable
quotas larger than the number of bits.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, considers count layers. The extremal quota
probability for fixed individual marginals without any independence hypothesis is proved here. -/
theorem dependent_quota_success {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ)
    (unit : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    let law := fun (W : Finset I → ℝ) => (∀ s,0≤W s) ∧ (∑ s,W s)=1 ∧
      ∀ i,(∑ s with i∈s,W s)=p i
    let hit := fun (W : Finset I → ℝ) => ∑ s with k≤s.card,W s
    let ok := fun t => t∈Set.Icc (0:ℝ) 1 ∧ (k:ℝ)*t≤∑ i,min (p i) t
    (∀ t,t∈Set.Icc (0:ℝ) 1 → ((∃ W,law W ∧ t≤hit W) ↔ ok t)) ∧
      ∃ W,law W ∧ IsGreatest {t | ok t} (hit W) := by
  classical
  intro law hit ok; let H := univ.filter (fun s : Finset I => k≤s.card)
  have existsW := attain p 0 unit (by simpa using sum_nonneg (s := univ) (fun i _ => (unit i).1))
  have valid W (h : law W) : ok (hit W) := by
    have pn : 0≤hit W := sum_nonneg (fun s _ => h.1 s)
    have le : hit W≤1 := (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun s _ _ => h.1
      s)).trans_eq h.2.1
    let m := fun i => ∑ s∈H with i∈s,W s
    have up i : m i≤min (p i) (hit W) := le_min ((sum_le_sum_of_subset_of_nonneg
      (filter_subset_filter _ (filter_subset ..)) (fun s _ _ => h.1 s)).trans_eq (h.2.2 i))
      (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun s _ _ => h.1 s))
    have count : (∑ i,m i)=∑ s∈H,(s.card:ℝ)*W s := by
      dsimp only [m]; simp_rw [sum_filter]; rw [sum_comm]; simp
    refine ⟨⟨pn,le⟩,le_trans ?_ (sum_le_sum (fun i _ => up i))⟩; rw [count]; dsimp only [hit]
    rw [mul_sum]
    exact sum_le_sum fun s hs => mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_filter.mp
      hs).2) (h.1 s)
  have atLeast t (ht : ok t) : ∃ W,law W ∧ t≤hit W := by
    by_cases z : t=0
    · obtain ⟨W,nn,one,m,_⟩ := existsW; exact ⟨W,⟨nn,one,m⟩,z ▸ (valid W ⟨nn,one,m⟩).1.1⟩
    let q := fun i => min (p i) t/t; let r := fun i => (p i-min (p i) t)/(1-t)
    have pt := lt_of_le_of_ne ht.1.1 (Ne.symm z)
    have uq i : q i∈Set.Icc (0:ℝ) 1 := ⟨div_nonneg (le_min (unit i).1 ht.1.1) ht.1.1,
      (div_le_one pt).mpr (min_le_right ..)⟩
    have enough : (k:ℝ)≤∑ i,q i := by dsimp only [q]; rw [←sum_div]; exact (le_div_iff₀ pt).mpr ht.2
    obtain ⟨Q,nn,mass,marg,supp⟩ := attain q k uq enough
    have sure : hit Q=1 := by
      rw [←mass]; dsimp only [hit]; rw [sum_filter]; apply sum_congr rfl; intro s _
      split_ifs with h
      · rfl
      · exact (supp s (lt_of_not_ge h)).symm
    by_cases one : t=1
    · have e i : q i=p i := by simp [q,one,min_eq_left (unit i).2]
      exact ⟨Q,⟨nn,mass,fun i => (marg i).trans (e i)⟩,one ▸ sure.ge⟩
    have den := sub_pos.mpr (ht.1.2.lt_of_ne one)
    have ur i : r i∈Set.Icc (0:ℝ) 1 := by
      dsimp only [r]
      refine ⟨div_nonneg (sub_nonneg.mpr (min_le_left ..)) den.le,(div_le_one den).mpr ?_⟩
      rw [min_def]; split_ifs <;> linarith only [(unit i).2,ht.1.2]
    obtain ⟨R,nr,r₁,rm,
      _⟩ := attain r 0 ur (by simpa using sum_nonneg (s := univ) (fun i _ => (ur i).1))
    let W := fun s => t*Q s+(1-t)*R s
    have rwgt i : t*q i+(1-t)*r i=p i := by dsimp only [q,r]; field_simp [pt.ne',den.ne']; ring
    refine ⟨W,⟨fun s => add_nonneg (mul_nonneg pt.le (nn s)) (mul_nonneg den.le (nr s)),?_,?_⟩,?_⟩
    · dsimp only [W]; simp_rw [sum_add_distrib,←mul_sum,mass,r₁]; ring
    · intro i; dsimp only [W]; simp_rw [sum_add_distrib,←mul_sum,marg,rm,rwgt]
    · dsimp only [hit,W]; simp_rw [sum_add_distrib,←mul_sum]; change t≤t*hit Q+(1-t)*hit R
      rw [sure,mul_one]
      exact le_add_of_nonneg_right (mul_nonneg den.le (sum_nonneg fun s _ => nr s))
  have S := (isCompact_Icc (a := (0:ℝ)) (b := 1)).inter_right (isClosed_le (f := fun t : ℝ =>
    (k:ℝ)*t) (g := fun t => ∑ i,min (p i) t) (by fun_prop) (by fun_prop))
  obtain ⟨t,ht,top⟩ := S.exists_isMaxOn (show ∃ t,t∈Set.Icc (0:ℝ) 1 ∩ {t | (k:ℝ)*t≤∑ i,
    min (p i) t} from ⟨0,by simp [min_eq_right (unit _).1]⟩) continuous_id.continuousOn
  obtain ⟨W,h,good⟩ := atLeast t ht; have eq : hit W=t := le_antisymm (top (valid W h)) good
  refine ⟨?_,W,h,by rw [eq]; exact ⟨ht,fun a hi => top hi⟩⟩; intro a ua; constructor
  · rintro ⟨V,v,al⟩; obtain ⟨K,nn,_,_,_⟩ := existsW
    have s := valid V v; by_cases z : hit V=0
    · have e : a=0 := le_antisymm (al.trans_eq z) ua.1; simp [ok,e,min_eq_right (unit _).1]
    let d := a/hit V; have h0 := lt_of_le_of_ne s.1.1 (Ne.symm z)
    have dt : d≤1 := (div_le_one h0).mpr al
    have cap i : d*min (p i) (hit V)≤min (p i) a := by
      refine le_min ((mul_le_mul_of_nonneg_right dt (le_min (unit i).1 s.1.1)).trans (by simp)) ?_
      exact (mul_le_mul_of_nonneg_left (min_le_right ..) (div_nonneg ua.1 h0.le)).trans_eq
        (div_mul_cancel₀ _ z)
    have e := mul_le_mul_of_nonneg_left s.2 (show 0≤d from div_nonneg ua.1 h0.le)
    rw [Finset.mul_sum univ (fun i => min (p i) (hit V)) d] at e
    have id : d*((k:ℝ)*hit V)=(k:ℝ)*a := by dsimp [d]; field_simp
    change d*((k:ℝ)*hit V)≤∑ i,d*min (p i) (hit V) at e
    rw [id] at e; exact ⟨ua,e.trans (sum_le_sum fun i _ => cap i)⟩
  · exact atLeast a

end MathlibExt.Probability

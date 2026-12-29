/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Graph.Hierholzer
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! # Joining forced traffic into a closed tape service tour -/

@[expose] public section
namespace LoadTour
open Finset Cslib.Algorithms.Lean Cslib.Algorithms.Lean.Hierholzer

private def transfer {V : Type*} (P : V → ℤ) (L : List (V × V)) : ℤ :=
  (L.map (fun e => P e.1 - P e.2)).sum
private theorem cat {V : Type*} (P : V → ℤ) (A B : List (V × V)) :
    transfer P (A++B) = transfer P A + transfer P B := by simp [transfer]
private theorem many {V : Type*} (P : V → ℤ) (e : V × V) (n : ℕ) :
    transfer P (List.replicate n e) = n * (P e.1 - P e.2) := by simp [transfer]

private noncomputable def mkGraph {V : Type*} [Fintype V] [DecidableEq V]
    (L : List (V × V)) : DirectedAdjacency V where
  vertices := (univ : Finset V).toList
  vertices_nodup := nodup_toList _
  vertices_complete := by simp
  adjacency x := (L.filter (fun e => e.1 = x)).map Prod.snd

private theorem outgoing {V : Type*} [DecidableEq V] (x : V) (L : List (V × V)) :
    (((L.filter (fun e => e.1 = x)).map Prod.snd).map (x,·)) = L.filter (fun e => e.1 = x) := by
  induction L with
  | nil => rfl
  | cons e L ih => obtain ⟨u,v⟩:=e; by_cases a : u = x <;> simp [a,ih]

private theorem grouped {V : Type*} [Fintype V] [DecidableEq V] (L : List (V × V)) :
    (edgeList (mkGraph L)).Perm L := by
  classical
  apply List.perm_iff_count.mpr; rintro ⟨i,j⟩
  simp only [edgeList,edgeListOf,mkGraph,outgoing,List.count_eq_countP,List.countP_flatMap,
    sum_map_toList,Function.comp_apply]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp only [List.countP_filter]; apply List.countP_congr; aesop
  intro v _ ne; apply List.countP_eq_zero.mpr; intro e he; have h:=(List.mem_filter.mp he).2
  simp_all only [mem_univ,ne_eq,List.mem_filter,and_true,decide_eq_true_eq,beq_iff_eq]
  rintro rfl; exact ne h.symm

private theorem edge {V : Type*} [Fintype V] [DecidableEq V] (L : List (V × V)) (a b : V) :
    (mkGraph L).Edge a b ↔ (a,b) ∈ L := by
  change b ∈ (List.filter (fun e : V × V => e.1 = a) L).map Prod.snd ↔ _
  simp only [List.mem_map,List.mem_filter,decide_eq_true_eq]; constructor
  · rintro ⟨⟨i,j⟩,⟨h,rfl⟩,rfl⟩; exact h
  · intro h; exact ⟨_,⟨h,rfl⟩,rfl⟩

private def shade {n : ℕ} (k : ℕ) (x : Fin (n + 1)) : ℤ := if x.val < k then 1 else 0

private theorem slice {n : ℕ} (L : List (Fin (n + 1) × Fin (n + 1))) (x : Fin (n + 1)) :
    transfer (shade (x.val + 1)) L - transfer (shade x.val) L =
      ((L.map Prod.fst).count x : ℤ) - (L.map Prod.snd).count x := by
  induction L with
  | nil => simp [transfer]
  | cons e L ih =>
    obtain ⟨a,b⟩:=e
    simp only [transfer,List.map_cons,List.sum_cons] at ih ⊢
    simp only [List.count_cons,beq_iff_eq,Nat.cast_add]
    simp only [shade,Fin.ext_iff] at *; split_ifs <;> omega

private theorem ends {n : ℕ} (L : List (Fin (n + 1) × Fin (n + 1))) :
    transfer (shade 0) L = 0 ∧ transfer (shade (n + 1)) L = 0 := by
  have A (e : Fin (n + 1) × Fin (n + 1)) : shade 0 e.1 - shade 0 e.2 = 0 := by simp [shade]
  have B (e : Fin (n + 1) × Fin (n + 1)) : shade (n + 1) e.1 - shade (n + 1) e.2 = 0 := by
    simp [shade,e.1.isLt,e.2.isLt]
  simp [transfer,A,B]

private theorem balanced {n : ℕ} (L : List (Fin (n + 1) × Fin (n + 1))) :
    IsBalanced (mkGraph L) ↔ ∀ k : Fin n, transfer (shade (k.val + 1)) L = 0 := by
  have p:=grouped L
  have test : IsBalanced (mkGraph L) ↔ ∀ i,(L.map Prod.fst).count i = (L.map Prod.snd).count i := by
    constructor
    · intro h i; have q:=h i ((mkGraph L).vertices_complete i)
      rwa [(p.map Prod.fst).count_eq i,(p.map Prod.snd).count_eq i] at q
    · intro h i _; rw [(p.map Prod.fst).count_eq i,(p.map Prod.snd).count_eq i]; exact h i
  rw [test]; constructor
  · intro eq k
    have all (j : ℕ) (le : j ≤ n + 1) : transfer (shade j) L = 0 := by
      induction j with
      | zero => exact (ends L).1
      | succ j ih =>
        let i : Fin (n + 1) := ⟨j,by omega⟩
        have h:=slice L i; rw [eq] at h
        change transfer (shade (j + 1)) L - transfer (shade j) L = _ at h
        rw [ih (by omega)] at h; omega
    exact all _ (by omega)
  · intro eq i
    have all j (le : j ≤ n + 1) : transfer (shade j) L = 0 := by
      by_cases zero : j = 0; · subst j; exact (ends L).1
      by_cases last : j = n + 1; · subst j; exact (ends L).2
      have z:=eq (⟨j - 1,by omega⟩ : Fin n); change transfer (shade (j - 1 + 1)) L = 0 at z
      rwa [show j - 1 + 1 = j by omega] at z
    have h:=slice L i; rw [all _ (by omega),all _ (by omega)] at h; omega

private noncomputable def moves {n : ℕ} (u d : Fin n → ℕ) : List (Fin (n + 1) × Fin (n + 1)) :=
  (univ : Finset (Fin n)).toList.flatMap (fun i => List.replicate (u i) (i.castSucc,i.succ) ++
    List.replicate (d i) (i.succ,i.castSucc))

private theorem cutMoves {n : ℕ} (u d : Fin n → ℕ) (k : Fin n) :
    transfer (shade (k.val + 1)) (moves u d) = (u k : ℤ) - d k := by
  let w:=shade (n:=n) (k.val + 1)
  have concat' (ks : List (Fin n)) : transfer w (ks.flatMap (fun i =>
      List.replicate (u i) (i.castSucc,i.succ) ++ List.replicate (d i) (i.succ,i.castSucc))) =
      (ks.map (fun i => if i = k then (u k : ℤ) - d k else 0)).sum := by
    induction ks with
    | nil => simp [transfer]
    | cons i ks ih =>
      simp only [List.flatMap_cons,cat,many,ih,List.map_cons,List.sum_cons]; congr 1
      rcases lt_trichotomy i.val k.val with lt|eq|lt
      · have h : i ≠ k := Fin.ne_of_lt lt
        simp [w,shade,show i.val < k.val + 1 by omega,show i.val + 1 < k.val + 1 by omega,h]
      · have h : i = k := Fin.ext eq; subst i; simp [w,shade,sub_eq_add_neg]
      · have h : i ≠ k := Ne.symm (Fin.ne_of_lt lt)
        simp [w,shade,show ¬i.val < k.val + 1 by omega,show ¬i.val + 1 < k.val + 1 by omega,h]
  rw [moves,concat',sum_map_toList]; simp

private theorem liveMoves {n : ℕ} (u d : Fin n → ℕ) (a b : Fin (n + 1)) :
    (a,b) ∈ moves u d ↔ (∃ k, 0 < u k ∧ a = k.castSucc ∧ b = k.succ) ∨
      ∃ k, 0 < d k ∧ a = k.succ ∧ b = k.castSucc := by
  simp only [moves,List.mem_flatMap,mem_toList,mem_univ,true_and,List.mem_append,List.mem_replicate,
    Prod.mk.injEq,ne_eq,Nat.pos_iff_ne_zero,exists_or]

private def rootAccess {V : Type*} (s : V) (L : List (V × V)) :=
  ∀ i j, (i,j) ∈ L → Relation.ReflTransGen (fun x y => (x,y) ∈ L) s i

private theorem physical {V : Type*} [Fintype V] [DecidableEq V] (L : List (V × V)) (s : V) :
    (∃ W, IsEulerCircuit (mkGraph L) s W) ↔ IsBalanced (mkGraph L) ∧ rootAccess s L := by
  have rel : (mkGraph L).Edge = fun x y => (x,y) ∈ L :=
    funext (fun a => funext (fun b => propext (edge ..)))
  constructor
  · rintro ⟨W,ok⟩; refine ⟨isBalanced_of_isEulerCircuit ok,?_⟩
    have perm:=ok.2.2.trans (grouped L)
    have path (a : V) (l : List V) (sub : ∀ e ∈ walkEdges (a::l), e ∈ L) :
        ∀ x ∈ a::l, Relation.ReflTransGen (fun u v => (u,v) ∈ L) a x := by
      induction l generalizing a with
      | nil => intro x hx; obtain rfl := List.mem_singleton.mp hx; exact .refl
      | cons b l ih =>
        intro x hx; rcases List.mem_cons.mp hx with rfl|rest; · exact .refl
        apply Relation.ReflTransGen.head (r:=fun u v => (u,v) ∈ L) (sub (a,b) (by simp [walkEdges]))
        exact ih b (fun e he => sub e (by
          simp only [walkEdges,List.tail_cons,List.zip_cons_cons,List.mem_cons]
          exact Or.inr he)) _ rest
    intro i j e; have mem:=perm.mem_iff.mpr e
    cases W with
    | nil => simp [walkEdges] at mem
    | cons a l =>
      obtain rfl : a = s := Option.some.inj ok.1
      apply path _ _ (fun e h => perm.mem_iff.mp h)
      exact List.of_mem_zip mem |>.1
  · rintro ⟨bal,acc⟩; apply (exists_isEulerCircuit_iff _ _ ?_).mpr bal
    intro i j h; change Relation.ReflTransGen (mkGraph L).Edge s i; rw [rel]
    exact acc _ _ ((edge ..).mp h)

/-- **The signed loaded traffic at a boundary fixes the return imbalance of empty head moves.**
Jobs are a list of directed pairs of stops on a tape numbered zero through $n$. A job goes
indivisibly from its pickup to its delivery, with no service at intermediate cells. At the cut
after site $k$ count positive source-minus-destination mass on the left. The required signed
number of rightward empty moves is the negative of that net flow. It may itself be negative.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, ordered tape cells and motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape positions. The loaded-job cut imbalance is local. Defined here. -/
def deficit {n : ℕ} (jobs : List (Fin (n + 1) × Fin (n + 1))) (k : Fin n) : ℤ :=
  (jobs.map (fun e => (if e.2.val ≤ k.val then (1:ℤ) else 0) -
    (if e.1.val ≤ k.val then 1 else 0))).sum

private theorem duty {n : ℕ} (jobs : List (Fin (n + 1) × Fin (n + 1))) (k : Fin n) :
    deficit jobs k= -transfer (shade (k.val + 1)) jobs := by
  induction jobs with
  | nil => simp [deficit,transfer]
  | cons e l ih =>
    simp only [deficit,transfer,List.map_cons,List.sum_cons] at *
    simp only [shade,Nat.lt_succ_iff] at ih ⊢; linarith

/-- **A service tour visits every requested directed job and every priced empty step exactly once.**
A finite tape has stops zero through $n$ and a given depot $s$. Each listed job is one
indivisible move. On link $k$ choose natural counts $u_k,d_k$ of right and left empty steps.
The complete route starts and ends at the depot and its consecutive pairs are a rearrangement
of all job and empty edges, counting multiplicities. Repeated jobs need not be distinguished
in the vertex record; their occurrences can still be assigned individually.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, ordered tape cells and motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies local tape steps. The closed loaded-tour register is local. Defined here. -/
def tour {n : ℕ} (jobs : List (Fin (n + 1) × Fin (n + 1))) (s : Fin (n + 1)) (u d : Fin n → ℕ) :=
  ∃ W : List (Fin (n + 1)), W.head?=some s ∧ W.getLast?=some s ∧
    (walkEdges W).Perm (jobs++(univ : Finset (Fin n)).toList.flatMap (fun i =>
      List.replicate (u i) (i.castSucc,i.succ) ++ List.replicate (d i) (i.succ,i.castSucc)))

private theorem law {n : ℕ} (j : List (Fin (n + 1) × Fin (n + 1))) (s : Fin (n + 1))
    (u d : Fin n → ℕ) :
    tour j s u d ↔ (∀ k, (u k : ℤ) - d k = deficit j k) ∧ rootAccess s (j++moves u d) := by
  let L:=j++moves u d
  have e : tour j s u d ↔ ∃ W, IsEulerCircuit (mkGraph L) s W := by
    apply exists_congr; intro W; unfold IsEulerCircuit IsEulerPath
    change (_ ∧ _ ∧ (walkEdges W).Perm L) ↔ _
    exact and_congr_right' (and_congr_right'
      ⟨fun p => p.trans (grouped L).symm,fun p => p.trans (grouped L)⟩)
  rw [e,physical,balanced]; apply and_congr_left'; apply forall_congr'; intro k
  dsimp only [L]; rw [cat,cutMoves,duty]; omega


/-- **A bridge set adds both empty directions on top of the compulsory cut traffic.**
The finite line has a named depot and directed job occurrences. A job is usable in its given
direction. On each adjacent link, the sign of the loaded deficit permits the compulsory empty
direction, and selecting that link as a bridge permits both directions. The set connects
exactly when each usable edge can be started from the depot along such edges. Stops with no
work need not be visited and no order of the individual jobs is assumed.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, ordered tape cells and motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies adjacent tape sites. The forced-traffic support test is local. Defined here. -/
def connects {n : ℕ} (j : List (Fin (n + 1) × Fin (n + 1))) (s : Fin (n + 1))
    (S : Finset (Fin n)) :=
  let edge := fun a b => (a,b) ∈ j ∨
    (∃ k, (0 < deficit j k ∨ k ∈ S) ∧ a = k.castSucc ∧ b = k.succ) ∨
    ∃ k, (deficit j k < 0 ∨ k ∈ S) ∧ a = k.succ ∧ b = k.castSucc
  ∀ a b, edge a b → Relation.ReflTransGen edge s a

private theorem support {n : ℕ} (j : List (Fin (n + 1) × Fin (n + 1))) (s : Fin (n + 1))
    (z : Fin n → ℕ) (S : Finset (Fin n)) (pos : ∀ i, 0 < z i ↔ i ∈ S) :
    rootAccess s (j++moves (fun i => (deficit j i).toNat + z i)
      (fun i => (-deficit j i).toNat + z i)) ↔
      connects j s S := by
  have A i : 0 < (deficit j i).toNat + z i ↔ 0 < deficit j i ∨ i ∈ S := by rw [←pos]; omega
  have B i : 0 < (-deficit j i).toNat + z i ↔ deficit j i < 0 ∨ i ∈ S := by rw [←pos]; omega
  simp only [rootAccess,connects,List.mem_append,liveMoves,A,B]

/-- **The exact empty-travel budget is the forced cut bill plus twice a connecting bridge price.**
On the finite numbered tape, jobs with given pickup and delivery stops may run in any order.
A tour starts and ends at the named depot. Unit empty moves on each link have the same natural
price in both directions; loaded travel itself is excluded from the bill. A closed tour fits
a given inclusive budget exactly when some connecting bridge set fits after charging the
absolute loaded imbalance on every cut and two further traversals on each selected link.
No bridge needs more than one extra traversal in each direction in an attaining tour.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, ordered tape cells and motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape travel. The priced bridge characterization is local. Proved here. -/
theorem surcharge {n : ℕ} (j : List (Fin (n + 1) × Fin (n + 1))) (s : Fin (n + 1))
    (fee : Fin n → ℕ) (B : ℕ) :
    (∃ u d : Fin n → ℕ, tour j s u d ∧ (∑ i, fee i * (u i + d i)) ≤ B) ↔
    ∃ S : Finset (Fin n), connects j s S ∧
      (∑ i, fee i * (deficit j i).natAbs) + 2 * (∑ i ∈ S, fee i) ≤ B := by
  classical
  have price (S : Finset (Fin n)) :
      (∑ i, fee i * ((deficit j i).natAbs + 2 * (if i ∈ S then 1 else 0))) =
      (∑ i, fee i * (deficit j i).natAbs) + 2 * (∑ i ∈ S, fee i) := by
    simp_rw [Nat.mul_add]; rw [sum_add_distrib,mul_sum]; congr 1
    simp [Nat.mul_comm]
  constructor
  · rintro ⟨u,d,ok,cheap⟩; obtain ⟨net,access⟩:=(law j s u d).mp ok
    let z:=fun i => min (u i) (d i); let S:=univ.filter (fun i => 0 < z i)
    have live i : 0 < z i ↔ i ∈ S := by simp [S]
    have U : (fun i => (deficit j i).toNat + z i) = u := by
      funext i; have t:=net i; dsimp only [z]; omega
    have D : (fun i => (-deficit j i).toNat + z i) = d := by
      funext i; have t:=net i; dsimp only [z]; omega
    refine ⟨S,(support j s z S live).mp (by simpa only [U,D] using access),?_⟩
    rw [←price S]; apply le_trans (sum_le_sum (fun i _ => Nat.mul_le_mul_left (fee i) ?_)) cheap
    have delta:=net i
    have abs : (deficit j i).natAbs = (deficit j i).toNat + (-deficit j i).toNat := by omega
    have hu:=congrFun U i; have hd:=congrFun D i
    change (deficit j i).toNat + z i = u i at hu
    change (-deficit j i).toNat + z i = d i at hd
    rw [abs]; by_cases e : i ∈ S
    · have yes:=(live i).mpr e; rw [ite_eq_left e]; omega
    · rw [ite_eq_right e]; omega
  · rintro ⟨S,join,cheap⟩; let z:=fun i => if i ∈ S then 1 else 0
    let u:=fun i => (deficit j i).toNat + z i; let d:=fun i => (-deficit j i).toNat + z i
    have live i : 0 < z i ↔ i ∈ S := by by_cases h : i ∈ S <;> simp [z,h]
    refine ⟨u,d,(law j s u d).mpr ⟨?_,(support j s z S live).mpr join⟩,?_⟩
    · intro i; dsimp only [u,d]; omega
    · rw [←price S] at cheap
      apply le_trans (sum_le_sum (fun i _ => Nat.mul_le_mul_left (fee i) ?_)) cheap
      dsimp only [u,d,z]; omega


/-- **An attainable empty-travel budget has a bridge certificate with no removable link.**
On the finite tape with a specified depot, each directed job is indivisible and each empty
link traversal has the same nonnegative integer price in both directions. Whenever a closed
tour fits the given budget, some connecting bridge set fits the forced bill and its doubled
bridge price. Removing any single link from that set destroys the support condition. This
remains true when some links cost zero; an arbitrary cheapest set need not then be minimal.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, ordered tape cells and motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape motions. The irredundant surcharge certificate is local. Proved here. -/
theorem irredundant {n : ℕ} (j : List (Fin (n + 1) × Fin (n + 1))) (s : Fin (n + 1))
    (fee : Fin n → ℕ) (B : ℕ)
    (ok : ∃ u d, tour j s u d ∧ (∑ i, fee i * (u i + d i)) ≤ B) :
    ∃ S : Finset (Fin n), connects j s S ∧
      (∑ i, fee i * (deficit j i).natAbs) + 2 * (∑ i ∈ S, fee i) ≤ B ∧
      ∀ i ∈ S, ¬ connects j s (S.erase i) := by
  classical
  obtain ⟨A,join,bill⟩ := (surcharge j s fee B).mp ok
  let F := A.powerset.filter (connects j s)
  have start : A ∈ F := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,join⟩
  obtain ⟨S,hs,least⟩:=exists_min_image F Finset.card ⟨A,start⟩
  obtain ⟨sub,good⟩:=mem_filter.mp hs; have sa:=mem_powerset.mp sub
  have cheap : (∑ i ∈ S, fee i) ≤ ∑ i ∈ A, fee i :=
    sum_le_sum_of_subset_of_nonneg sa (fun _ _ _ => Nat.zero_le _)
  refine ⟨S,good,by omega,?_⟩; intro i hi still
  have mem : S.erase i ∈ F := mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset ..).trans sa),still⟩
  exact (card_erase_lt_of_mem hi).not_ge (least _ mem)


private def paint {n : ℕ} (C : Finset (Fin n)) : ℕ → Bool
  | 0 => false
  | k + 1 => if h : k < n then if (⟨k,h⟩ : Fin n) ∈ C then !(paint C k) else paint C k
    else paint C k

private noncomputable def blocks {n : ℕ} (c : Fin (n + 1) → Bool) :=
  ((univ : Finset (Fin (n + 1) × Fin (n + 1))).filter (fun e => c e.1 = c e.2)).toList.flatMap
    (fun e => [e,(e.2,e.1)])

private theorem blockEdge {n : ℕ} (c : Fin (n + 1) → Bool) (x y : Fin (n + 1)) :
    (x,y) ∈ blocks c ↔ c x = c y := by
  simp only [blocks,List.mem_flatMap,mem_toList,mem_filter,mem_univ,true_and,List.mem_cons,
    List.not_mem_nil,or_false,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a,b⟩,same,eq|⟨rfl,rfl⟩⟩
    · cases eq; exact same
    · exact same.symm
  · intro eq; exact ⟨(x,y),eq,Or.inl rfl⟩

private theorem noDebt {n : ℕ} (c : Fin (n + 1) → Bool) (k : Fin n) : deficit (blocks c) k = 0 := by
  rw [duty]; unfold blocks; generalize (Finset.toList _) = pairs
  induction pairs with
  | nil => simp [transfer]
  | cons e l ih => simp only [List.flatMap_cons,cat,neg_eq_zero] at *
                   rw [ih,add_zero]; simp [transfer]

/-- **Common empty schedules for balanced job batches can realize every finite hitting constraint.**
On a tape with $n$ links fix any depot. Each scenario prescribes a nonempty set of links.
There exist indivisible job batches, one per scenario, with zero loaded imbalance on every
cut. For every choice of equal forward and backward empty counts on each link, each batch
admits a closed tour with exactly those counts precisely when a used link belongs to its
prescribed set. The same counts are tested in all scenarios; the order of service may differ.
Thus a common support can be constrained by arbitrary overlapping sets, not just intervals.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, ordered tape cells and motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape motion. The common-support realization is local. Proved here. -/
theorem schedules {I : Type*} {n : ℕ} (C : I → Finset (Fin n)) (live : ∀ i, (C i).Nonempty)
    (s : Fin (n + 1)) : ∃ j : I → List (Fin (n + 1) × Fin (n + 1)),
      (∀ i k, deficit (j i) k = 0) ∧ ∀ z : Fin n → ℕ, ∀ i,
        tour (j i) s z z ↔ ∃ k ∈ C i, 0 < z k := by
  classical
  let c:=fun i (x : Fin (n + 1)) => paint (C i) x.val
  refine ⟨fun i => blocks (c i),fun i k => noDebt _ _,?_⟩; intro z i
  let L:=blocks (c i)++moves z z
  let E:=fun x y => (x,y) ∈ L
  have same x y (h : c i x = c i y) : E x y := List.mem_append_left _ ((blockEdge _ _ _).mpr h)
  have flip (k : Fin n) : c i k.castSucc ≠ c i k.succ ↔ k ∈ C i := by
    change paint (C i) k.val ≠ paint (C i) (k.val + 1) ↔ _
    have step : paint (C i) (k.val + 1) =
        (if k ∈ C i then !(paint (C i) k.val) else paint (C i) k.val) := by
      conv_lhs => unfold paint
      rw [dite_eq_left k.isLt]
    rw [step]
    by_cases h : k ∈ C i <;> simp [h]
  rw [law,and_iff_right (show ∀ k, (z k : ℤ)-z k = deficit (blocks (c i)) k from
    fun k => by rw [noDebt,sub_self])]
  constructor
  · intro reach; by_contra! no; obtain ⟨k,mem⟩:=live i
    have stays {a b} (h : E a b) : c i a = c i b := by
      rcases List.mem_append.mp h with job|step
      · exact (blockEdge ..).mp job
      · rcases (liveMoves ..).mp step with ⟨v,pos,rfl,rfl⟩|⟨v,pos,rfl,rfl⟩
        · by_contra ne; exact (Nat.not_lt_of_ge (no v ((flip v).mp ne))) pos
        · by_contra ne; exact (Nat.not_lt_of_ge (no v ((flip v).mp (Ne.symm ne)))) pos
    have all x : c i s = c i x := by
      have h : Relation.ReflTransGen E s x := reach x x (same x x rfl)
      induction h with | refl => rfl | tail _ e ih => exact ih.trans (stays e)
    exact (flip k).mpr mem ((all _).symm.trans (all _))
  · rintro ⟨k,mem,pos⟩; have ne:=(flip k).mpr mem
    have lr : E k.castSucc k.succ :=
      List.mem_append_right _ ((liveMoves ..).mpr (.inl ⟨k,pos,rfl,rfl⟩))
    have rl : E k.succ k.castSucc :=
      List.mem_append_right _ ((liveMoves ..).mpr (.inr ⟨k,pos,rfl,rfl⟩))
    intro x _ _; change Relation.ReflTransGen E s x
    by_cases h : c i s = c i x; · exact .single (same _ _ h)
    by_cases left : c i s = c i k.castSucc
    · have right : c i k.succ = c i x := by revert ne h left; cases c i s <;> cases c i x <;>
                                             cases c i k.castSucc <;> cases c i k.succ <;> decide
      exact ((Relation.ReflTransGen.single (same _ _ left)).tail lr).tail (same _ _ right)
    · have a : c i s = c i k.succ ∧ c i k.castSucc = c i x := by
        revert ne h left; cases c i s <;> cases c i x <;>
          cases c i k.castSucc <;> cases c i k.succ <;> decide
      exact ((Relation.ReflTransGen.single (same _ _ a.1)).tail rl).tail (same _ _ a.2)

end LoadTour

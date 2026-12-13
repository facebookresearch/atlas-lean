/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # The first noncanonical equality record on a square board -/

@[expose] public section
namespace GridRival
open Finset
variable {I : Type*} [LinearOrder I] [Fintype I]
private abbrev Cell (I : Type*) := I × I
private def ax (d : Bool) (p : Cell I) := if d then p.1 else p.2
private def line (d : Bool) (r : I) : Finset (Cell I) :=
  if d then {r} ×ˢ univ else univ ×ˢ {r}
omit [LinearOrder I] in
private theorem onLine (d : Bool) (r : I) (u : Cell I) : u ∈ line d r ↔ ax d u = r := by
  obtain ⟨i,j⟩:=u; cases d <;> simp [line,ax,eq_comm]
omit [LinearOrder I] in
private theorem width (d : Bool) (r : I) : (line d r).card = Fintype.card I := by
  cases d <;> simp [line]
omit [LinearOrder I] in
private theorem meet {a b : Bool} (ne : a ≠ b) (i j : I) :
    ∃ u : Cell I, u ∈ line a i ∧ u ∈ line b j := by
  cases a <;> cases b
  · contradiction
  · exact ⟨(j,i),by simp [line]⟩
  · exact ⟨(i,j),by simp [line]⟩
  · contradiction

/-- **A color class pays for pairs separated in both coordinates.**
The cells have ordered row and column names. Compare every pair from different rows and
different columns. A pair from the given class produces a positive equality answer and is
charged once, using increasing row order. Sharing a column or row incurs no charge.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, deterministic decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies coordinate queries.
The square equality-query inventory is local. Defined here. -/
def pairs (S : Finset (I × I)) := (S ×ˢ S).filter (fun e => e.1.1 < e.2.1 ∧ e.1.2 ≠ e.2.2)

omit [Fintype I] in
private theorem member {S : Finset (Cell I)} {a b : Cell I} :
    (a,b) ∈ pairs S ↔ (a ∈ S ∧ b ∈ S) ∧ a.1 < b.1 ∧ a.2 ≠ b.2 := by simp [pairs]
omit [Fintype I] in
private theorem ordered {S : Finset (Cell I)} {a b : Cell I} (aa : a ∈ S) (bb : b ∈ S)
    (row : a.1 ≠ b.1) (col : a.2 ≠ b.2) : (a,b) ∈ pairs S ∨ (b,a) ∈ pairs S := by
  rcases lt_or_gt_of_ne row with l|l
  · exact Or.inl (member.mpr ⟨⟨aa,bb⟩,l,col⟩)
  · exact Or.inr (member.mpr ⟨⟨bb,aa⟩,l,col.symm⟩)
omit [Fintype I] in
private theorem monotonePairs {S T : Finset (Cell I)} (sub : S ⊆ T) : pairs S ⊆ pairs T := by
  rintro ⟨x,y⟩ h; obtain ⟨⟨a,b⟩,e⟩:=member.mp h; exact member.mpr ⟨⟨sub a,sub b⟩,e⟩

private theorem star [Nonempty I] {S : Finset (Cell I)} (zero : (pairs S).card = 0) :
    ∃ d r, S ⊆ line d r := by
  classical
  by_cases used : S.Nonempty
  · obtain ⟨a,ha⟩:=used
    have join {x y : Cell I} (hx : x ∈ S) (hy : y ∈ S) : x.1 = y.1 ∨ x.2 = y.2 := by
      by_contra! h; have z:=ordered hx hy h.1 h.2; rw [card_eq_zero.mp zero] at z; simp at z
    by_cases row : ∀ x ∈ S, x.1 = a.1
    · exact ⟨true,a.1,fun x hx => (onLine ..).mpr (row x hx)⟩
    · push Not at row; obtain ⟨b,hb,ne⟩:=row; have ba:=(join hb ha).resolve_left ne
      refine ⟨false,a.2,fun x hx => (onLine ..).mpr ?_⟩; change x.2 = a.2
      have p:=join hx ha; have q:=join hx hb; grind
  · exact ⟨true,Classical.arbitrary I,fun _ h => (used ⟨_,h⟩).elim⟩

omit [Fintype I] in
private theorem crossing {S : Finset (Cell I)} (a b x : Cell I) (ab : (a, b) ∈ pairs S)
    (hx : x ∈ S)
    (hit : (x.1 ≠ a.1 ∧ x.2 ≠ a.2) ∨ (x.1 ≠ b.1 ∧ x.2 ≠ b.2)) :
    (pairs (S.erase x)).card < (pairs S).card := by
  have left (y) (hy : y ∈ S) (r : x.1 ≠ y.1) (c : x.2 ≠ y.2) :
      ∃ z ∈ pairs S, z ∉ pairs (S.erase x) := by
    rcases ordered hx hy r c with h|h
    · exact ⟨(x,y),h,fun k => (mem_erase.mp (member.mp k).1.1).1 rfl⟩
    · exact ⟨(y,x),h,fun k => (mem_erase.mp (member.mp k).1.2).1 rfl⟩
  have sel:=member.mp ab; apply card_lt_card
  apply (ssubset_iff_of_subset (monotonePairs (erase_subset ..))).mpr
  exact hit.elim (fun t => left a sel.1.1 t.1 t.2) (fun t => left b sel.1.2 t.1 t.2)

omit [Fintype I] in
private theorem localBound (S : Finset (Cell I)) (yes : (pairs S).Nonempty) :
    S.card ≤ (pairs S).card + 2 := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨⟨a,b⟩,ab⟩:=yes; obtain ⟨⟨ha,hb⟩,rr,cc⟩:=member.mp ab
    by_cases extra : ∃ x ∈ S, x ≠ a ∧ x ≠ b ∧ ((x.1 ≠ a.1 ∧ x.2 ≠ a.2) ∨ (x.1 ≠ b.1 ∧ x.2 ≠ b.2))
    · obtain ⟨x,hx,xa,xb,hit⟩:=extra; have smaller:=crossing a b x ab hx hit
      have ab' := member.mpr ⟨⟨mem_erase.mpr ⟨xa.symm,ha⟩,mem_erase.mpr ⟨xb.symm,hb⟩⟩,rr,cc⟩
      have q:=ih _ (erase_ssubset hx) ⟨_,ab'⟩; rw [card_erase_of_mem hx] at q; omega
    · let u : Cell I := (a.1,b.2); let v : Cell I := (b.1,a.2)
      let T : Finset (Cell I) := {a,b,u,v}
      have sub : S ⊆ T := by
        intro x hx; by_cases xa : x = a; · simp [xa,T]
        by_cases xb : x = b; · simp [xb,T]
        have no := fun h => extra ⟨x,hx,xa,xb,h⟩
        dsimp only [T,u,v]; simp only [mem_insert,mem_singleton]
        grind [Prod.ext_iff]
      have four : T.card ≤ 4 := by
        dsimp [T]; apply le_trans (card_insert_le ..)
        have h:=card_insert_le b ({u,v} : Finset _); have z:=card_insert_le u ({v} : Finset _)
        simp at z; omega
      have upper:=card_le_card sub; have lower:=card_pos.mpr ⟨_,ab⟩
      by_cases small : S.card ≤ 3; · omega
      have eq : S = T := eq_of_subset_of_card_le sub (by omega)
      have hu : u ∈ S := by rw [eq]; simp [T]
      have hv : v ∈ S := by rw [eq]; simp [T]
      have uv : (u,v) ∈ pairs S := member.mpr ⟨⟨hu,hv⟩,rr,cc.symm⟩
      have diff : (a,b) ≠ (u,v) := by
        intro h; exact cc (congrArg (fun z : Cell I × Cell I => z.1.2) h)
      have two : 1 < (pairs S).card := one_lt_card.mpr ⟨_,ab,_,uv,diff⟩; omega

private def cells (c : I × I → I) (i : I) := univ.filter (fun x => c x = i)
private theorem inCell {c : I × I → I} {i : I} {u : I × I} : u ∈ cells c i ↔ c u = i := by
  simp [cells]

/-- **The board bill counts false coincidences across all same-color classes.**
The finite square has as many available class names as rows, and its column roster is the
same size. All-negative is the reference answer on every different-row, different-column
pair. The cost of an arbitrary labeling is the number of distinct probes disagreeing with it.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, deterministic decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies equality readouts as
queries. This square discrepancy bill is local. Defined here. -/
def bill (c : I × I → I) := ∑ i, (pairs (univ.filter (fun x => c x = i))).card

private theorem dominant (c : I × I → I) (n : ℕ) (size : Fintype.card I = n) (big : 4 ≤ n)
    (cheap : bill c ≤ n - 1) : ∃ b : I, (∀ i, i ≠ b → (pairs (cells c i)).card = 0) ∧
      (cells c b).card ≤ n + 1 ∧
      ((pairs (cells c b)).card > 0 → (cells c b).card ≤ bill c + 2) := by
  classical
  let _ : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let C:=cells c; let B:=fun i => (pairs (C i)).card; let K:=univ.filter (fun i => 0 < B i)
  have full : (∑ i,(C i).card) = n * n := by simp [C,cells,sum_card_fiberwise_eq_card_filter,size]
  have bound i : (C i).card + (if i ∈ K then n - 2 else 0) ≤ n + B i := by
    by_cases h : 0 < B i
    · have s : (C i).card ≤ B i + 2 := localBound _ (card_pos.mp h)
      simpa [K,h] using (show (C i).card + (n - 2) ≤ n + B i by omega)
    · have zero : B i = 0 := by omega
      obtain ⟨d,r,sub⟩:=star (S:=C i) zero; have s:=card_le_card sub
      rw [width,size] at s; simp [K,h]; omega
  have sum:=sum_le_sum (s:=univ) (fun i _ => bound i)
  simp only [sum_add_distrib,full,sum_ite_mem,univ_inter,sum_const,card_univ,size,
    nsmul_eq_mul] at sum
  change (∑ i,B i) ≤ n - 1 at cheap
  change n * n + K.card * (n - 2) ≤ n * n+∑ i,B i at sum
  have atMost : K.card ≤ 1 := by
    by_contra! no; have h : 2 * (n - 2) ≤ K.card * (n - 2) := Nat.mul_le_mul_right _ no
    omega
  by_cases ne : K.Nonempty
  · obtain ⟨b,hb⟩:=ne
    have own:=single_le_sum (s:=univ) (f:=B) (fun _ _ => Nat.zero_le _) (mem_univ b)
    have pos : 0 < B b := (mem_filter.mp hb).2
    have bd : (C b).card ≤ B b + 2 := localBound _ (card_pos.mp pos)
    refine ⟨b,?_,(show (C b).card ≤ n + 1 by omega),fun _ => bd.trans (Nat.add_le_add_right own _)⟩
    intro i ib; change B i = 0; by_contra! z
    exact ib (card_le_one.mp atMost i (mem_filter.mpr ⟨mem_univ _,by omega⟩) b hb)
  · let b:=Classical.arbitrary I
    have zero i : B i = 0 := by
      by_contra! h; exact ne ⟨i,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩
    obtain ⟨d,r,m⟩:=star (S:=C b) (zero b); have s:=card_le_card m; rw [width,size] at s
    exact ⟨b,fun i _ => zero i,(show (C b).card ≤ n + 1 by omega),fun h => by
      change 0 < B b at h; rw [zero b] at h; omega⟩


private theorem near (c : I × I → I) (big : 4 ≤ Fintype.card I)
    (cheap : bill c ≤ Fintype.card I - 1) : ∃ (d : Bool) (f : I ≃ I),
      (univ.filter (fun p : I × I => f (c p) ≠ ax d p)).card ≤ 1 ∧
      ((univ.filter (fun p : I × I => f (c p) ≠ ax d p)).card > 0 →
        Fintype.card I - 1 ≤ bill c) := by
  classical
  let n:=Fintype.card I; let C:=cells c; let _ : Nonempty I:=Fintype.card_pos_iff.mp (by omega)
  obtain ⟨b,others,cap,localB⟩:=dominant c n rfl big cheap
  change (C b).card ≤ n + 1 at cap
  change 0 < (pairs (C b)).card → (C b).card ≤ bill c + 2 at localB
  let K:=(univ : Finset I).erase b
  have sep {i j} (ij : i ≠ j) {x} (xi : x ∈ C i) (xj : x ∈ C j) : False :=
    ij ((inCell.mp xi).symm.trans (inCell.mp xj))
  have opt (i : I) (hi : i ∈ K) := star (others i (mem_erase.mp hi).1)
  let dir:=fun i => if hi : i ∈ K then (opt i hi).choose else true
  let idx:=fun i => if hi : i ∈ K then (opt i hi).choose_spec.choose else b
  let L:=fun i => line (dir i) (idx i)
  have sub i (hi : i ∈ K) : C i ⊆ L i := by
    simpa [L,dir,idx,hi] using (opt i hi).choose_spec.choose_spec
  let loss:=fun i => n - (C i).card
  have full : (∑ i,(C i).card) = n * n := by simp [C,cells,sum_card_fiberwise_eq_card_filter,n]
  have lk : K.card = n - 1 := by simp [K,n]
  have widths : (∑ i ∈ K,(C i).card) + (∑ i ∈ K,loss i) = K.card * n := by
    rw [←sum_add_distrib]; apply Eq.trans (sum_congr rfl (g:=fun _ => n) ?_) (by simp)
    intro i hi; have le:=card_le_card (sub i hi)
    rw [show L i = line (dir i) (idx i) by rfl,width] at le
    dsimp only [loss,n]; omega
  have slack : (∑ i ∈ K,loss i) ≤ 1 := by
    have su:=sum_erase_add univ (fun i => (C i).card) (mem_univ b); change _ + (C b).card= _ at su
    change (∑ i ∈ K,(C i).card) + (C b).card=∑ i,(C i).card at su
    rw [full] at su; rw [lk, Nat.sub_mul,Nat.one_mul] at widths
    nlinarith [Nat.sub_add_cancel (show n ≤ n * n by nlinarith only [big])]
  have each i (hi : i ∈ K) : loss i ≤ 1 :=
    le_trans (single_le_sum (fun _ _ => Nat.zero_le _) hi) slack
  let P:=K.filter (fun i => loss i = 0)
  have many : 1 < P.card := by
    let T:=K.filter (fun i => loss i ≠ 0)
    have subcount : T.card≤∑ i ∈ K,loss i := by
      have h : ∀ i ∈ K, (if i ∈ T then 1 else 0) ≤ loss i := by
        intro i _; by_cases t : i ∈ T; · have v:=(mem_filter.mp t).2; simp [t]; omega
        · simp [t]
      have v:=sum_le_sum h; have st : T ⊆ K := filter_subset ..
      simpa only [sum_ite_mem,inter_eq_right.mpr st,sum_const,nsmul_eq_mul,Nat.mul_one,
        Nat.cast_id] using v
    have eq:=card_filter_add_card_filter_not (s:=K) (p:=fun i => loss i = 0)
    change P.card + T.card = K.card at eq; omega
  obtain ⟨u,hu,v,hv,uv⟩:=one_lt_card.mp many
  have entire i (hi : i ∈ P) : C i = L i := by
    have ⟨mem,eq⟩:=mem_filter.mp hi; apply eq_of_subset_of_card_le (sub i mem)
    dsimp only [L]; rw [width]; change n ≤ (C i).card; change n - (C i).card = 0 at eq; omega
  have par : dir u = dir v := by
    by_contra ne; obtain ⟨x,a,b'⟩:=meet ne (idx u) (idx v)
    apply sep uv (x:=x) <;> rwa [entire _ (by assumption)]
  have orient i (hi : i ∈ K) : dir i = dir u := by
    by_contra ne; have iu : i ≠ u := fun e => ne (e ▸ rfl)
    have iv : i ≠ v := fun e => ne (e ▸ par.symm)
    obtain ⟨p,ip,up⟩:=meet ne (idx i) (idx u)
    obtain ⟨q,iq,vq⟩:=meet (fun e => ne (e.trans par.symm)) (idx i) (idx v)
    have pu : p ∈ C u := (entire u hu) ▸ up; have qv : q ∈ C v := (entire v hv) ▸ vq
    have a : p ∈ L i \ C i := mem_sdiff.mpr ⟨ip,fun h => sep iu h pu⟩
    have b' : q ∈ L i \ C i := mem_sdiff.mpr ⟨iq,fun h => sep iv h qv⟩
    have miss : (L i \ C i).card ≤ 1 := by
      rw [card_sdiff_of_subset (sub i hi),show (L i).card = n from width ..]; exact each i hi
    have eq:=card_le_one.mp miss p a q b'; exact sep uv pu (eq ▸ qv)
  have inj : Set.InjOn idx (↑K) := by
    intro i hi j hj e; by_contra ij
    have cross : L i = L j := by dsimp only [L]; rw [orient i hi,orient j hj,e]
    have both : C i ∪ C j ⊆ L j := union_subset (cross ▸ sub i hi) (sub j hj)
    have lim:=card_le_card both
    rw [card_union_of_disjoint (disjoint_left.mpr (fun _ a b => sep ij a b)),
      show (L j).card = n from width ..] at lim
    have a:=each i hi; have b':=each j hj; dsimp only [loss] at a b'; omega
  have absent : ∃ r : I, r ∉ K.image idx := by
    by_contra! h; have eq:=eq_univ_of_forall h; have v:=card_image_le (s:=K) (f:=idx)
    rw [eq,card_univ,lk] at v; change n ≤ n - 1 at v; omega
  obtain ⟨r,out⟩:=absent
  let m:=fun i => if i = b then r else idx i
  have one : Function.Injective m := by
    intro i j same
    by_cases ib : i = b
    · by_cases jb : j = b
      · exact ib.trans jb.symm
      · have eq : r = idx j := by simpa only [m,ib,jb,↓reduceIte] using same
        exact False.elim (out (eq ▸ mem_image_of_mem idx (mem_erase.mpr ⟨jb,mem_univ j⟩)))
    · by_cases jb : j = b
      · have eq : idx i = r := by simpa only [m,ib,jb,↓reduceIte] using same
        exact False.elim (out (eq ▸ mem_image_of_mem idx (mem_erase.mpr ⟨ib,mem_univ i⟩)))
      · exact inj (mem_erase.mpr ⟨ib,mem_univ _⟩) (mem_erase.mpr ⟨jb,mem_univ _⟩)
          (by simpa only [m,ib,jb,↓reduceIte] using same)
  let f:=Equiv.ofBijective m ⟨one,Finite.surjective_of_injective one⟩
  have rest (x : I × I) (ne : c x ≠ b) : f (c x) = ax (dir u) x := by
    have hk : c x ∈ K := mem_erase.mpr ⟨ne,mem_univ _⟩
    have e:=(onLine ..).mp (sub _ hk (inCell.mpr rfl)); rw [orient _ hk] at e
    change m _ = _; simpa [m,ne] using e.symm
  let lineB:=line (dir u) (f b)
  have inside : lineB ⊆ C b := by
    intro x xx; apply inCell.mpr; by_contra ne
    exact ne (f.injective ((rest x ne).trans ((onLine ..).mp xx)))
  have gap : (univ.filter (fun x : I × I => f (c x) ≠ ax (dir u) x)) = C b \ lineB := by
    ext x; simp only [mem_filter,mem_univ,true_and,mem_sdiff,C,inCell]; by_cases m : c x = b
    · simp [m,lineB,onLine,ne_comm]
    · simp [m,rest x m]
  refine ⟨dir u,f,?_,?_⟩ <;> rw [gap,card_sdiff_of_subset inside,show lineB.card = n from width ..]
  · change (C b).card - n ≤ 1; omega
  · change 0 < (C b).card - n → n - 1 ≤ bill c
    intro positive; by_cases z : (pairs (C b)).card = 0
    · obtain ⟨d,r,sub⟩:=star z; have q:=card_le_card sub; rw [width] at q
      change (C b).card ≤ n at q
      omega
    · have bd:=localB (by omega); omega

/-- **Every low-cost third grid labeling is a single-site error in a row or column labeling.**
The square has the same finite ordered roster of at least four rows, columns and available
colors. All equality probes in different rows and columns are expected to be negative. If
at most $q-1$ unordered probes disagree, one bijective renaming of the colors agrees with
either row or column names at all but at most one physical site. If any mismatch remains
under that alignment then the bill is at least $q-1$, so it equals the cutoff. No prescribed
number of cells of each color is assumed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, deterministic decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies equality queries.
The near-extremal grid classification is local. Proved here. -/
theorem rigidity (c : I × I → I) (big : 4 ≤ Fintype.card I) (cheap : bill c ≤ Fintype.card I - 1) :
    ∃ (row : Bool) (f : I ≃ I),
      let mis := (univ.filter (fun x : I × I => f (c x) ≠ (if row then x.1 else x.2))).card
      mis ≤ 1 ∧ (0 < mis → Fintype.card I - 1 ≤ bill c) := near c big cheap


/-- **One recolored site attains the discrepancy bound for every square of size at least four.**
Start with the row as the color of each cell of a finite square with at least four names.
Move the cell in row $a$ and column $t$ to the color of a strictly later row $b$, leaving
every other cell unchanged. Exactly $q-1$ distinct probes become positive when there are
$q$ names. No bijective color renaming makes this a pure row or column labeling.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, deterministic decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies individual queries.
The sharp third-pattern witness is local. Proved here. -/
theorem attain (a b t : I) (ab : a < b) (big : 4 ≤ Fintype.card I) :
    let c := fun x : I × I => if x = (a,t) then b else x.1
    bill c = Fintype.card I - 1 ∧ ∀ f : I ≃ I,
      (∃ x, f (c x) ≠ x.1) ∧ ∃ x, f (c x) ≠ x.2 := by
  classical
  intro c; let p:=(a,t); let T:=(univ : Finset I).erase t
  let edge:=fun j : I => (p,(b,j))
  have what (x : Cell I) : x ∈ cells c b ↔ x = p ∨ x.1 = b := by
    rw [inCell]; dsimp only [c]; by_cases eq : x = p <;> simp [p] at eq ⊢ <;> simp [eq]
  have exactEdges : pairs (cells c b) = T.image edge := by
    ext e; obtain ⟨x,y⟩:=e; simp only [member,mem_image]; constructor
    · rintro ⟨⟨hx,hy⟩,lt,ne⟩
      rcases (what _).mp hx with rfl|ex <;> rcases (what _).mp hy with rfl|ey
      · exact False.elim (lt_irrefl _ lt)
      · refine ⟨y.2,mem_erase.mpr ⟨ne.symm,mem_univ _⟩,?_⟩
        exact Prod.ext rfl (Prod.ext ey.symm rfl)
      · change x.1 < a at lt; rw [ex] at lt; exact False.elim (ab.not_gt lt)
      · rw [ex,ey] at lt; exact False.elim (lt_irrefl _ lt)
    · rintro ⟨j,h,eq⟩; change (p,(b,j)) = (x,y) at eq; cases eq
      exact ⟨⟨(what _).mpr (.inl rfl),(what _).mpr (.inr rfl)⟩,ab,(mem_erase.mp h).1.symm⟩
  have empty i (ib : i ≠ b) : (pairs (cells c i)).card = 0 := by
    have row x (v : x ∈ cells c i) : x.1 = i := by
      have eq:=inCell.mp v; change (if x = (a,t) then b else x.1) = i at eq
      split_ifs at eq with s; · exact False.elim (ib eq.symm)
      · exact eq
    rw [card_eq_zero]; apply eq_empty_iff_forall_notMem.mpr; rintro ⟨x,y⟩ h
    obtain ⟨⟨l,r⟩,lt,_⟩:=member.mp h; rw [row x l,row y r] at lt; exact lt_irrefl _ lt
  constructor
  · change (∑ i,(pairs (cells c i)).card) = _
    rw [sum_eq_single_of_mem b (mem_univ _) (fun i _ ib => empty i ib),exactEdges,
      card_image_of_injective _ (fun i j eq => congrArg (fun e : Cell I × Cell I => e.2.2) eq)]
    simp [T]
  · intro f; have other : ∃ z : I, z ≠ t := by
      by_contra! all
      have tiny : (univ : Finset I).card ≤ 1 :=
        card_le_one.mpr (fun i _ j _ => (all i).trans (all j).symm)
      rw [card_univ] at tiny; omega
    obtain ⟨j,jt⟩:=other; have ep:=inCell.mp ((what p).mpr (.inl rfl))
    have eb:=inCell.mp ((what (b,j)).mpr (.inr rfl)); constructor
    · by_contra! same; have h:=same p; have k:=same (b,j); rw [ep] at h; rw [eb] at k
      exact ab.ne (h.symm.trans k)
    · by_contra! same; have h:=same p; have k:=same (b,j); rw [ep] at h; rw [eb] at k
      exact jt (k.symm.trans h)

end GridRival

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Find

/-! # Matching with contracts: markets and choice

Hatfield and Milgrom, *Matching with Contracts*, American Economic Review 95 (2005), 913–935,
§I, take a finite universe of contracts, so every subset is a menu. Here the contract type `X`
need not be finite: menus, chosen bundles and each doctor's list are finite. The iteration in
`Contracts.Stability` separately assumes that `X` is finite.

Each contract names one doctor and one hospital; the same pair may sign on different terms.

* A doctor `d` ranks the contracts that name `d` in a list `dpref d`, best first; contracts not
  on the list are unacceptable. From a menu `S` the doctor chooses the first listed contract
  available in `S` (`doctorChoice`), or nothing. This is unit demand.
* A hospital `h` has a choice function `choose h` over menus. It chooses only contracts of `S`
  that name `h`, at most one contract per doctor (feasibility), and satisfies the irrelevance of
  rejected contracts (IRC) of Aygün and Sönmez, *Matching with Contracts: Comment*, American
  Economic Review 103 (2013): if `choose h T ⊆ S ⊆ T` then `choose h S = choose h T`. Every
  choice that maximizes a strict ranking of feasible sets has these properties
  (`rankedChoice`, `Market.ofRanked`).

`chooseD S` and `chooseH S` are the aggregate choices, `rejectD` and `rejectH` the rejected
contracts. A set `Y` is *stable* (`IsStable`, HM Definition 1 with the IRC correction) when both
sides choose all of `Y` from `Y`, and no hospital `h` and set `Z ≠ choose h Y` satisfies
`Z = choose h (Y ∪ Z)` and `Z ⊆ chooseD (Y ∪ Z)`: the hospital and the doctors named in `Z` would
all choose `Z` if it were offered alongside `Y`.

Reports: a doctor's list may repeat contracts; only first occurrences matter
(`normalize_doctorChoice`, `normalize_isStable`), so the reports are exactly the strict rankings
of finite subsets of the doctor's own contracts. A one-to-many admissions market uses
one contract per resident–program pair and must supply incidence: each program's choice uses only
its own contracts (`hospital_of_mem_choose`) and at most one per resident
(`doctor_injOn_choose`), and each resident lists only own contracts (`dpref_doctor`).

Hospital *substitutes* (`Substitutes`): `S ⊆ T → choose h T ∩ S ⊆ choose h S`, equivalently
rejections grow with the menu. The *law of aggregate demand* (`LawOfAggregateDemand`) says the
number of chosen contracts grows with the menu. Doctors' choices always satisfy the rejection
form of substitutes (`rejectD_mono`), although the chosen set is not monotone.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.Contracts

open Finset

/-! ### First available element of a ranked list -/

section ListChoice

variable {α : Type*}

/-- Choosing from a smaller menu: if `c` is the first `Q`-element of `l`, `P ⊆ Q` and `c`
satisfies `P`, then `c` is the first `P`-element of `l`. -/
theorem find?_eq_some_of_imp {P Q : α → Bool} (hPQ : ∀ a, P a = true → Q a = true) :
    ∀ {l : List α} {c : α}, l.find? Q = some c → P c = true → l.find? P = some c
  | [], _, h, _ => by simp at h
  | a :: l, c, h, hc => by
    cases hQa : Q a with
    | false =>
      have hPa : P a = false := by
        cases hp : P a
        · rfl
        · simp [hPQ a hp] at hQa
      rw [List.find?_cons_of_neg (by simp [hQa])] at h
      rw [List.find?_cons_of_neg (by simp [hPa])]
      exact find?_eq_some_of_imp hPQ h hc
    | true =>
      rw [List.find?_cons_of_pos hQa] at h
      obtain rfl := Option.some.inj h
      exact List.find?_cons_of_pos hc

theorem find?_eq_none_of_imp {P Q : α → Bool} (hPQ : ∀ a, P a = true → Q a = true)
    {l : List α} (h : l.find? Q = none) : l.find? P = none := by
  rw [List.find?_eq_none] at h ⊢
  exact fun a ha hPa => h a ha (hPQ a hPa)

/-- Two first-available elements that each satisfy the other predicate coincide. -/
theorem eq_of_find?_eq_some {P Q : α → Bool} :
    ∀ {l : List α} {a b : α}, l.find? P = some a → l.find? Q = some b →
      P b = true → Q a = true → a = b
  | [], _, _, h, _, _, _ => by simp at h
  | x :: l, a, b, ha, hb, hPb, hQa => by
    cases hPx : P x <;> cases hQx : Q x
    · rw [List.find?_cons_of_neg (by simp [hPx])] at ha
      rw [List.find?_cons_of_neg (by simp [hQx])] at hb
      exact eq_of_find?_eq_some ha hb hPb hQa
    · rw [List.find?_cons_of_pos hQx] at hb
      obtain rfl := Option.some.inj hb
      simp [hPx] at hPb
    · rw [List.find?_cons_of_pos hPx] at ha
      obtain rfl := Option.some.inj ha
      simp [hQx] at hQa
    · rw [List.find?_cons_of_pos hPx] at ha
      rw [List.find?_cons_of_pos hQx] at hb
      exact (Option.some.inj ha).symm.trans (Option.some.inj hb)

/-- Keep the first occurrence of each element. A ranked list with repetitions induces the same
choices as its first occurrences (`find?_firstOccurrences`). Unlike `List.dedup`, which keeps
last occurrences, this preserves the ranking. -/
def firstOccurrences [DecidableEq α] : List α → List α
  | [] => []
  | a :: l => a :: (firstOccurrences l).filter fun b => decide (b ≠ a)

theorem mem_firstOccurrences [DecidableEq α] {a : α} :
    ∀ {l : List α}, a ∈ firstOccurrences l ↔ a ∈ l
  | [] => Iff.rfl
  | b :: l => by
    simp only [firstOccurrences, List.mem_cons, List.mem_filter, mem_firstOccurrences,
      decide_eq_true_eq]
    by_cases h : a = b <;> simp [h]

theorem nodup_firstOccurrences [DecidableEq α] : ∀ l : List α, (firstOccurrences l).Nodup
  | [] => List.nodup_nil
  | a :: l => by
    rw [firstOccurrences, List.nodup_cons]
    refine ⟨fun h => ?_, (nodup_firstOccurrences l).filter _⟩
    simp at h

theorem find?_filter_of_imp {p q : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = true → q x = true) → (l.filter q).find? p = l.find? p
  | [], _ => rfl
  | x :: l, h => by
    have hl : ∀ y ∈ l, p y = true → q y = true := fun y hy => h y (List.mem_cons_of_mem x hy)
    cases hp : p x
    · rw [List.find?_cons_of_neg (by simp [hp])]
      cases hq : q x
      · rw [List.filter_cons_of_neg (by simp [hq])]
        exact find?_filter_of_imp hl
      · rw [List.filter_cons_of_pos hq, List.find?_cons_of_neg (by simp [hp])]
        exact find?_filter_of_imp hl
    · rw [List.find?_cons_of_pos hp, List.filter_cons_of_pos (h x List.mem_cons_self hp),
        List.find?_cons_of_pos hp]

theorem find?_firstOccurrences [DecidableEq α] (p : α → Bool) :
    ∀ l : List α, (firstOccurrences l).find? p = l.find? p
  | [] => rfl
  | a :: l => by
    rw [firstOccurrences]
    cases hp : p a
    · rw [List.find?_cons_of_neg (by simp [hp]), List.find?_cons_of_neg (by simp [hp]),
        find?_filter_of_imp, find?_firstOccurrences p l]
      intro x _ hx
      simp only [decide_eq_true_eq]
      rintro rfl
      simp [hp] at hx
    · rw [List.find?_cons_of_pos hp, List.find?_cons_of_pos hp]

end ListChoice

/-! ### Markets -/

/-- A market with bilateral contracts. Doctors rank finite lists of acceptable contracts;
hospitals choose feasible bundles from finite menus and satisfy irrelevance of rejected contracts.
The contract type itself need not be finite. In Hatfield and Milgrom (2005), §I, the contract
universe is finite, so these menus range over all subsets. Distinct contracts can specify
different terms for the same doctor–hospital pair. -/
structure Market (D H X : Type*) [DecidableEq X] where
  /-- The doctor named in a contract. -/
  doctor : X → D
  /-- The hospital named in a contract. -/
  hospital : X → H
  /-- Doctor `d`'s acceptable contracts, best first. -/
  dpref : D → List X
  /-- A doctor lists only contracts that name that doctor. -/
  dpref_doctor : ∀ d, ∀ x ∈ dpref d, doctor x = d
  /-- Hospital `h`'s choice from a menu. -/
  choose : H → Finset X → Finset X
  /-- A chosen contract was offered. -/
  choose_subset : ∀ h S, choose h S ⊆ S
  hospital_of_mem_choose : ∀ h S, ∀ x ∈ choose h S, hospital x = h
  /-- One hospital cannot choose two different contracts with the same doctor. -/
  doctor_injOn_choose : ∀ h S, ∀ x ∈ choose h S, ∀ y ∈ choose h S, doctor x = doctor y → x = y
  /-- Removing only rejected offers leaves the hospital's choice unchanged. -/
  choose_irc : ∀ h S T, choose h T ⊆ S → S ⊆ T → choose h S = choose h T

namespace Market

variable {D H X : Type*} [DecidableEq X] (m : Market D H X)

/-- Doctor `d`'s choice from the menu `S`: the best acceptable contract of `d` in `S`. -/
def doctorChoice (d : D) (S : Finset X) : Option X :=
  (m.dpref d).find? fun x => decide (x ∈ S)

/-- The doctors' aggregate choice: each contract of `S` that its doctor chooses from `S`. -/
def chooseD (S : Finset X) : Finset X :=
  S.filter fun x => m.doctorChoice (m.doctor x) S = some x

/-- Contracts of `S` rejected by their doctors. -/
def rejectD (S : Finset X) : Finset X := S \ m.chooseD S

/-- The hospitals' aggregate choice: each contract of `S` chosen by its hospital from `S`. -/
def chooseH (S : Finset X) : Finset X :=
  S.filter fun x => x ∈ m.choose (m.hospital x) S

/-- Contracts of `S` rejected by their hospitals. -/
def rejectH (S : Finset X) : Finset X := S \ m.chooseH S

/-- An allocation names each doctor at most once. -/
def IsAllocation (S : Finset X) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, m.doctor x = m.doctor y → x = y

/-- A hospital's choices satisfy substitutes if a contract chosen from a finite menu remains
chosen from every smaller menu containing it. This is the finite-menu extension of Hatfield and
Milgrom (2005), §II: for their finite universe it tests every pair of nested menus. It does not
require all contracts chosen from the smaller menu to survive an expansion. -/
def Substitutes : Prop :=
  ∀ h S T, S ⊆ T → m.choose h T ∩ S ⊆ m.choose h S

/-- For each hospital $h$ and finite menus $S ⊆ T$, $|C_h(S)| ≤ |C_h(T)|$, even if $X$ is infinite.
Hatfield and Milgrom (2005, §III, p. 923) test all nested subsets of their finite contract set. -/
def LawOfAggregateDemand : Prop := ∀ h S T, S ⊆ T → (m.choose h S).card ≤ (m.choose h T).card

/-- Both sides choose all of `Y` from `Y`, and no hospital and its doctors can block with a
finite bundle. In Hatfield–Milgrom (2005), Definition 1, all bundles are finite. -/
def IsStable (Y : Finset X) : Prop :=
  m.chooseD Y = Y ∧ m.chooseH Y = Y ∧
    ∀ h Z, Z = m.choose h (Y ∪ Z) → Z ⊆ m.chooseD (Y ∪ Z) → Z = m.choose h Y

/-! #### Doctor choice -/

variable {m}

theorem doctorChoice_mem {d : D} {S : Finset X} {x : X} (h : m.doctorChoice d S = some x) :
    x ∈ S := by
  simpa using List.find?_some h

theorem doctorChoice_mem_dpref {d : D} {S : Finset X} {x : X}
    (h : m.doctorChoice d S = some x) : x ∈ m.dpref d :=
  List.mem_of_find?_eq_some h

theorem doctor_of_doctorChoice {d : D} {S : Finset X} {x : X}
    (h : m.doctorChoice d S = some x) : m.doctor x = d :=
  m.dpref_doctor d x (doctorChoice_mem_dpref h)

/-- Doctor choice is consistent: the choice from `T` is still chosen from any `S ⊆ T` that
contains it. -/
theorem doctorChoice_of_subset {d : D} {S T : Finset X} {c : X} (hST : S ⊆ T)
    (hT : m.doctorChoice d T = some c) (hc : c ∈ S) : m.doctorChoice d S = some c :=
  find?_eq_some_of_imp (fun a ha => by simp only [decide_eq_true_eq] at ha ⊢; exact hST ha) hT
    (by simpa using hc)

theorem doctorChoice_eq_none_of_subset {d : D} {S T : Finset X} (hST : S ⊆ T)
    (hT : m.doctorChoice d T = none) : m.doctorChoice d S = none :=
  find?_eq_none_of_imp (fun a ha => by simp only [decide_eq_true_eq] at ha ⊢; exact hST ha) hT

theorem doctorChoice_eq_none_iff {d : D} {S : Finset X} :
    m.doctorChoice d S = none ↔ ∀ x ∈ m.dpref d, x ∉ S := by
  simp [doctorChoice, List.find?_eq_none]

/-- The choice from `S` is weakly better than every acceptable contract in `S`: if `x` is chosen
from `S`, `y` from `T`, `y ∈ S` and `x ∈ T`, then `x = y`. -/
theorem doctorChoice_unique {d : D} {S T : Finset X} {x y : X}
    (hS : m.doctorChoice d S = some x) (hT : m.doctorChoice d T = some y) (hy : y ∈ S)
    (hx : x ∈ T) : x = y :=
  eq_of_find?_eq_some hS hT (by simpa using hy) (by simpa using hx)

/-- Only the doctor's own acceptable contracts matter. -/
theorem doctorChoice_congr {d : D} {S T : Finset X} (h : ∀ y ∈ m.dpref d, y ∈ S ↔ y ∈ T) :
    m.doctorChoice d S = m.doctorChoice d T :=
  List.find?_congr rfl fun a ha => by simp [h a ha]

theorem mem_chooseD {S : Finset X} {x : X} :
    x ∈ m.chooseD S ↔ m.doctorChoice (m.doctor x) S = some x := by
  simp only [chooseD, mem_filter, and_iff_right_iff_imp]
  exact doctorChoice_mem

theorem chooseD_subset (S : Finset X) : m.chooseD S ⊆ S := filter_subset _ _

theorem isAllocation_chooseD (S : Finset X) : m.IsAllocation (m.chooseD S) := by
  intro x hx y hy hxy
  rw [mem_chooseD] at hx hy
  rw [hxy] at hx
  exact Option.some.inj (hx.symm.trans hy)

theorem doctorChoice_eq_some_iff_mem_chooseD {d : D} {S : Finset X} {x : X} :
    m.doctorChoice d S = some x ↔ x ∈ m.chooseD S ∧ m.doctor x = d := by
  constructor
  · intro h
    have hd := doctor_of_doctorChoice h
    exact ⟨mem_chooseD.2 (hd ▸ h), hd⟩
  · rintro ⟨h, rfl⟩
    exact mem_chooseD.1 h

/-- Doctors' aggregate choice satisfies IRC. -/
theorem doctorChoice_eq_of_chooseD_subset {d : D} {S T : Finset X} (hTS : m.chooseD T ⊆ S)
    (hST : S ⊆ T) : m.doctorChoice d S = m.doctorChoice d T := by
  cases hT : m.doctorChoice d T with
  | none => exact doctorChoice_eq_none_of_subset hST hT
  | some c =>
    exact doctorChoice_of_subset hST hT (hTS (doctorChoice_eq_some_iff_mem_chooseD.1 hT).1)

theorem chooseD_eq_of_chooseD_subset {S T : Finset X} (hTS : m.chooseD T ⊆ S) (hST : S ⊆ T) :
    m.chooseD S = m.chooseD T := by
  ext x
  rw [mem_chooseD, mem_chooseD, doctorChoice_eq_of_chooseD_subset hTS hST]

theorem doctorChoice_chooseD (d : D) (S : Finset X) :
    m.doctorChoice d (m.chooseD S) = m.doctorChoice d S :=
  doctorChoice_eq_of_chooseD_subset subset_rfl (chooseD_subset S)

theorem mem_rejectD {S : Finset X} {x : X} :
    x ∈ m.rejectD S ↔ x ∈ S ∧ m.doctorChoice (m.doctor x) S ≠ some x := by
  simp [rejectD, mem_chooseD]

/-- Unit demand implies substitutes in rejection form. -/
theorem rejectD_mono {S T : Finset X} (hST : S ⊆ T) : m.rejectD S ⊆ m.rejectD T := by
  intro x hx
  rw [mem_rejectD] at hx ⊢
  exact ⟨hST hx.1, fun hT => hx.2 (doctorChoice_of_subset hST hT hx.1)⟩

/-! #### Hospital choice -/

theorem mem_chooseH {S : Finset X} {x : X} :
    x ∈ m.chooseH S ↔ x ∈ m.choose (m.hospital x) S := by
  simp only [chooseH, mem_filter, and_iff_right_iff_imp]
  exact fun h => m.choose_subset _ _ h

theorem chooseH_subset (S : Finset X) : m.chooseH S ⊆ S := filter_subset _ _

theorem choose_subset_chooseH (h : H) (S : Finset X) : m.choose h S ⊆ m.chooseH S := by
  intro x hx
  rw [mem_chooseH, m.hospital_of_mem_choose h S x hx]
  exact hx

theorem mem_choose_iff {h : H} {S : Finset X} {x : X} :
    x ∈ m.choose h S ↔ x ∈ m.chooseH S ∧ m.hospital x = h := by
  constructor
  · intro hx
    exact ⟨choose_subset_chooseH h S hx, m.hospital_of_mem_choose h S x hx⟩
  · rintro ⟨hx, rfl⟩
    exact mem_chooseH.1 hx

/-- A hospital chooses from its own contracts: other hospitals' contracts are irrelevant. -/
theorem choose_filter_hospital (h : H) (S : Finset X) [DecidableEq H] :
    m.choose h (S.filter fun x => m.hospital x = h) = m.choose h S :=
  m.choose_irc h _ S
    (fun x hx => mem_filter.2 ⟨m.choose_subset h S hx, m.hospital_of_mem_choose h S x hx⟩)
    (filter_subset _ _)

theorem mem_rejectH {S : Finset X} {x : X} :
    x ∈ m.rejectH S ↔ x ∈ S ∧ x ∉ m.choose (m.hospital x) S := by
  simp [rejectH, mem_chooseH]

theorem rejectH_mono (hs : m.Substitutes) {S T : Finset X} (hST : S ⊆ T) :
    m.rejectH S ⊆ m.rejectH T := by
  intro x hx
  rw [mem_rejectH] at hx ⊢
  exact ⟨hST hx.1, fun hT => hx.2 (hs _ S T hST (mem_inter.2 ⟨hT, hx.1⟩))⟩

/-- Hospital choices satisfy substitutes iff aggregate rejection `rejectH` is monotone on menus. -/
theorem substitutes_iff_rejectH_mono :
    m.Substitutes ↔ ∀ S T : Finset X, S ⊆ T → m.rejectH S ⊆ m.rejectH T := by
  refine ⟨fun hs S T hST => rejectH_mono hs hST, fun hr h S T hST x hx => ?_⟩
  obtain ⟨hxT, hxS⟩ := mem_inter.1 hx
  have hxh := m.hospital_of_mem_choose h T x hxT
  by_contra hn
  have := hr S T hST (mem_rejectH.2 ⟨hxS, hxh ▸ hn⟩)
  exact (mem_rejectH.1 this).2 (hxh ▸ hxT)

/-! #### Stable sets -/

theorem IsStable.isAllocation {Y : Finset X} (hY : m.IsStable Y) : m.IsAllocation Y :=
  hY.1 ▸ isAllocation_chooseD Y

/-- Individual rationality for doctors: each contract in a stable set is the doctor's choice from
the set, in particular acceptable. -/
theorem IsStable.doctorChoice_eq {Y : Finset X} (hY : m.IsStable Y) {x : X} (hx : x ∈ Y) :
    m.doctorChoice (m.doctor x) Y = some x :=
  mem_chooseD.1 (hY.1.symm ▸ hx)

/-- Individual rationality for hospitals: a stable set restricted to `h` is `h`'s choice. -/
theorem IsStable.choose_eq {Y : Finset X} (hY : m.IsStable Y) (h : H) [DecidableEq H] :
    m.choose h Y = Y.filter fun x => m.hospital x = h := by
  ext x
  rw [mem_choose_iff, hY.2.1, mem_filter]

/-! #### Reports with repetitions -/

variable (m) in
/-- The same market with every doctor's list replaced by its first occurrences. -/
def normalize : Market D H X :=
  { m with
    dpref := fun d => firstOccurrences (m.dpref d)
    dpref_doctor := fun d x hx => m.dpref_doctor d x (mem_firstOccurrences.1 hx) }

theorem normalize_dpref_nodup (d : D) : (m.normalize.dpref d).Nodup :=
  nodup_firstOccurrences _

/-- Repetitions in a ranked list never change a doctor's choice. -/
theorem normalize_doctorChoice (d : D) (S : Finset X) :
    m.normalize.doctorChoice d S = m.doctorChoice d S :=
  find?_firstOccurrences _ _

theorem normalize_chooseD (S : Finset X) : m.normalize.chooseD S = m.chooseD S := by
  ext x
  simp only [chooseD, mem_filter, normalize_doctorChoice]
  rfl

theorem normalize_isStable {Y : Finset X} : m.normalize.IsStable Y ↔ m.IsStable Y := by
  unfold IsStable
  simp only [normalize_chooseD]
  rfl

/-! ### Choice from a ranking of sets -/

/-- Choice by a strict ranking: the first set of `L` available in `S` (or `∅`). -/
def rankedChoice (L : List (Finset X)) (S : Finset X) : Finset X :=
  (L.find? fun A => decide (A ⊆ S)).getD ∅

theorem rankedChoice_subset (L : List (Finset X)) (S : Finset X) : rankedChoice L S ⊆ S := by
  unfold rankedChoice
  cases h : L.find? fun A => decide (A ⊆ S) with
  | none => simp
  | some A => simpa using List.find?_some h

theorem rankedChoice_eq_empty_or_mem (L : List (Finset X)) (S : Finset X) :
    rankedChoice L S = ∅ ∨ rankedChoice L S ∈ L := by
  unfold rankedChoice
  cases h : L.find? fun A => decide (A ⊆ S) with
  | none => simp
  | some A => exact Or.inr (List.mem_of_find?_eq_some h)

/-- Rationalization: every set ranked above the chosen one is unavailable. -/
theorem rankedChoice_spec {L : List (Finset X)} {S A : Finset X}
    (h : L.find? (fun B => decide (B ⊆ S)) = some A) :
    rankedChoice L S = A ∧ A ⊆ S ∧ ∃ l₁ l₂, L = l₁ ++ A :: l₂ ∧ ∀ B ∈ l₁, ¬ B ⊆ S := by
  refine ⟨by simp [rankedChoice, h], by simpa using List.find?_some h, ?_⟩
  obtain ⟨_, l₁, l₂, hL, hl₁⟩ := List.find?_eq_some_iff_append.1 h
  exact ⟨l₁, l₂, hL, fun B hB => by simpa using hl₁ B hB⟩

/-- Ranked choice satisfies IRC. -/
theorem rankedChoice_irc (L : List (Finset X)) {S T : Finset X} (hTS : rankedChoice L T ⊆ S)
    (hST : S ⊆ T) : rankedChoice L S = rankedChoice L T := by
  have himp : ∀ A : Finset X, decide (A ⊆ S) = true → decide (A ⊆ T) = true := fun A hA => by
    simp only [decide_eq_true_eq] at hA ⊢; exact hA.trans hST
  unfold rankedChoice at hTS ⊢
  cases hT : L.find? fun A => decide (A ⊆ T) with
  | none => rw [find?_eq_none_of_imp himp hT]
  | some A =>
    rw [hT] at hTS
    rw [find?_eq_some_of_imp himp hT (by simpa using hTS)]

/-- Unit demand: a ranking of sets with at most one contract each gives substitutable choice. -/
theorem rankedChoice_substitutes {L : List (Finset X)} (hL : ∀ A ∈ L, A.card ≤ 1)
    {S T : Finset X} (hST : S ⊆ T) : rankedChoice L T ∩ S ⊆ rankedChoice L S := by
  intro x hx
  obtain ⟨hxT, hxS⟩ := mem_inter.1 hx
  have hsub : rankedChoice L T ⊆ S := by
    intro y hy
    rcases rankedChoice_eq_empty_or_mem L T with he | hm
    · simp [he] at hy
    · rw [card_le_one.1 (hL _ hm) y hy x hxT]; exact hxS
  rw [rankedChoice_irc L hsub hST]
  exact hxT

/-- A market whose hospitals choose by strict rankings of feasible sets of their own contracts. -/
def ofRanked {D H : Type*} (doctor : X → D) (hospital : X → H) (dpref : D → List X)
    (dpref_doctor : ∀ d, ∀ x ∈ dpref d, doctor x = d) (hrank : H → List (Finset X))
    (hrank_hospital : ∀ h, ∀ A ∈ hrank h, ∀ x ∈ A, hospital x = h)
    (hrank_feasible : ∀ h, ∀ A ∈ hrank h, ∀ x ∈ A, ∀ y ∈ A, doctor x = doctor y → x = y) :
    Market D H X where
  doctor := doctor
  hospital := hospital
  dpref := dpref
  dpref_doctor := dpref_doctor
  choose h := rankedChoice (hrank h)
  choose_subset h := rankedChoice_subset (hrank h)
  hospital_of_mem_choose h S x hx := by
    rcases rankedChoice_eq_empty_or_mem (hrank h) S with he | hm
    · simp [he] at hx
    · exact hrank_hospital h _ hm x hx
  doctor_injOn_choose h S x hx y hy := by
    rcases rankedChoice_eq_empty_or_mem (hrank h) S with he | hm
    · simp [he] at hx
    · exact hrank_feasible h _ hm x hx y hy
  choose_irc h _ _ := rankedChoice_irc (hrank h)

end Market

end MathlibExt.GameTheory.Matching.Contracts

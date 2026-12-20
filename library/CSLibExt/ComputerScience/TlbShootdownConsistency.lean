/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Foundations.Semantics.PagedAddressTranslation

/-!
# Consistency of translation lookaside buffers under shootdown

Multi-core paged address translation: one page table per address-space identifier and one
tagged TLB per core. Translation steps reuse `translate` on the running address space's
slice; shootdown steps change one entry and invalidate that `(asid, vpn)` pair on every
core atomically; context-switch steps retarget a core, either flushing its TLB or keeping
tagged entries used only for the running identifier.

`Cslib.Semantics.PagedAddressTranslation.Asid` is the address-space identifier type and
`Cslib.Semantics.PagedAddressTranslation.Tlb` the per-core tagged cache from identifier
and page pairs to mappings. `Cslib.Semantics.PagedAddressTranslation.System` holds the
per-identifier tables, the per-core TLBs and the running identifier of each core, with
`Cslib.Semantics.PagedAddressTranslation.System.slice` selecting one core's entries for its
running identifier, `Cslib.Semantics.PagedAddressTranslation.System.Agrees` stating that
every cached entry equals its page's table mapping with a valid and present entry, and
`Cslib.Semantics.PagedAddressTranslation.System.translateCore` running one translation step
on a core. `Cslib.Semantics.PagedAddressTranslation.Shootdown` changes one page entry of
one identifier while removing that pair from every TLB; similarly
`Cslib.Semantics.PagedAddressTranslation.ContextSwitch` retargets one core, flushing or
keeping its TLB. `Cslib.Semantics.PagedAddressTranslation.Step` is one of the three steps
and `Cslib.Semantics.PagedAddressTranslation.Reachable` iterates them from empty TLBs. The
proof shows agreement by induction on reachability, using
`Cslib.Semantics.PagedAddressTranslation.translate_spec` for translation steps, injectivity
of linear-table entry addresses for shootdown steps and a flush-or-keep split for
context-switch steps, then derives the translate-equals-walk equation from agreement.

## Main results

* `Cslib.Semantics.PagedAddressTranslation.tlb_shootdown_consistency`: in every state
  reachable from empty TLBs, every TLB entry agrees with its identifier's page table, so
  translating through a core's running slice equals mapping the table walk to addresses.

## References

* R. H. Arpaci-Dusseau and A. C. Arpaci-Dusseau, *Operating Systems: Three Easy Pieces*,
  version 1.10, Arpaci-Dusseau Books, chapter 19 "Paging: Faster Translations (TLBs)",
  `https://pages.cs.wisc.edu/~remzi/OSTEP/vm-tlbs.pdf`: the TLB as a cache of
  virtual-to-physical translations with valid and protection bits, TLB miss handling by
  walking the page table, and Section 19.5 (context switches: flushing the TLB when the
  page-table base register changes, or address space identifiers, with the example of
  virtual page 10 mapped to frames 100 and 170). The book does not state the shootdown
  discipline or the invariant.
* D. L. Black, R. F. Rashid, D. B. Golub, C. R. Hill and R. V. Baron, "Translation
  lookaside buffer consistency: a software approach", *Proceedings of the Third
  International Conference on Architectural Support for Programming Languages and Operating
  Systems (ASPLOS III)*, ACM, 1989, pp. 113–122,
  `https://doi.org/10.1145/70082.68193`: Section 3 (the TLB consistency problem) and
  Section 4 (the shootdown solution).
-/

@[expose] public section

namespace Cslib.Semantics.PagedAddressTranslation

abbrev Asid := Nat

abbrev Tlb := Asid × Nat → Option Mapping

structure System (nCores : Nat) where
  tables : Asid → PageTable
  tlbs : Fin nCores → Tlb
  running : Fin nCores → Asid

def System.slice {nCores : Nat} (s : System nCores) (c : Fin nCores) : Cache :=
  fun page => s.tlbs c (s.running c, page)

def System.Agrees {nCores : Nat} (s : System nCores) : Prop :=
  ∀ (c : Fin nCores) (asid : Asid),
    Cache.AgreesWith (fun page => s.tlbs c (asid, page)) (s.tables asid)

def System.translateCore {nCores : Nat} (s : System nCores) (c : Fin nCores)
    (bits : Nat) (access : Access) (address : Nat) : System nCores :=
  let asid := s.running c
  let next := (translate (s.tables asid) (s.slice c) bits access address).2
  let tlb : Tlb := fun key => if key.1 = asid then next key.2 else s.tlbs c key
  { s with tlbs := Function.update s.tlbs c tlb }

def Shootdown {nCores : Nat} (s s' : System nCores) (asid : Asid) (page : Nat) : Prop :=
  (∀ a, a ≠ asid → s'.tables a = s.tables a) ∧
  (s'.tables asid).base = (s.tables asid).base ∧
  (s'.tables asid).entryBytes = (s.tables asid).entryBytes ∧
  (∀ addr, addr ≠ (s.tables asid).entryAddress page →
    (s'.tables asid).entryAt addr = (s.tables asid).entryAt addr) ∧
  (∀ c key, key ≠ (asid, page) → s'.tlbs c key = s.tlbs c key) ∧
  (∀ c, s'.tlbs c (asid, page) = none) ∧
  s'.running = s.running

def ContextSwitch {nCores : Nat} (s s' : System nCores) (c : Fin nCores)
    (asid : Asid) : Prop :=
  s'.tables = s.tables ∧
  s'.running = Function.update s.running c asid ∧
  (∀ c', c' ≠ c → s'.tlbs c' = s.tlbs c') ∧
  (s'.tlbs c = (fun _ => none) ∨ s'.tlbs c = s.tlbs c)

inductive Step {nCores : Nat} (bits : Nat) : System nCores → System nCores → Prop where
  | translateStep (c : Fin nCores) (access : Access) (address : Nat) (s : System nCores) :
      Step bits s (s.translateCore c bits access address)
  | shootdownStep (s s' : System nCores) (asid : Asid) (page : Nat) :
      Shootdown s s' asid page → Step bits s s'
  | switchStep (s s' : System nCores) (c : Fin nCores) (asid : Asid) :
      ContextSwitch s s' c asid → Step bits s s'

inductive Reachable {nCores : Nat} (bits : Nat) : System nCores → Prop where
  | initial (s : System nCores) : (∀ c, s.tlbs c = fun _ => none) → Reachable bits s
  | step (s s' : System nCores) : Reachable bits s → Step bits s s' → Reachable bits s'

private theorem entryAddress_injective (table : PageTable) {p1 p2 : Nat}
    (h : table.entryAddress p1 = table.entryAddress p2) : p1 = p2 := by
  unfold PageTable.entryAddress at h
  have hmul : p1 * table.entryBytes = p2 * table.entryBytes :=
    Nat.add_left_cancel h
  exact Nat.mul_right_cancel table.entryBytes_pos hmul

private theorem translate_fst_eq (table : PageTable) (cache : Cache) (bits : Nat)
    (access : Access) (address : Nat) (hcache : cache.AgreesWith table) :
    (translate table cache bits access address).1 =
      Except.map (fun m : Mapping => m.frame * pageSize bits + offset bits address)
        (walk table access (vpn bits address)) := by
  have hspec := translate_spec table cache bits access address hcache
  dsimp only at hspec
  obtain ⟨_, _, _, hmatch⟩ := hspec
  cases hwalk : walk table access (vpn bits address) with
  | error fault =>
    simp only [hwalk] at hmatch
    have hfst := congrArg Prod.fst hmatch
    simp only at hfst
    exact hfst
  | ok mapping =>
    simp only [hwalk] at hmatch
    obtain ⟨hres, _, _⟩ := hmatch
    have hfst := congrArg Prod.fst hres
    simp only at hfst
    exact hfst

private theorem reachable_agrees {nCores bits : Nat} {s : System nCores}
    (hreach : Reachable bits s) : s.Agrees := by
  induction hreach with
  | initial s hempty =>
    intro c asid page mapping hfound
    have h : (fun page => s.tlbs c (asid, page)) page = some mapping := hfound
    rw [hempty c] at h
    simp at h
  | @step s s' _ hstep ih =>
    cases hstep with
    | @translateStep c access address _ =>
      have hnext : (translate (s.tables (s.running c)) (s.slice c) bits access address).2.AgreesWith
          (s.tables (s.running c)) := by
        have hspec := translate_spec (s.tables (s.running c)) (s.slice c) bits access address
          (ih c (s.running c))
        dsimp only at hspec
        exact hspec.2.2.1
      have htables : (s.translateCore c bits access address).tables = s.tables := rfl
      have htlbs : (s.translateCore c bits access address).tlbs =
          Function.update s.tlbs c (fun key =>
            if key.1 = s.running c then
              (translate (s.tables (s.running c)) (s.slice c) bits access address).2 key.2
            else s.tlbs c key) := rfl
      intro c' asid' page' mapping' hfound
      simp only [htlbs] at hfound
      simp only [htables]
      by_cases hc : c' = c
      · rw [hc] at hfound
        rw [Function.update_self] at hfound
        dsimp only at hfound
        by_cases ha : asid' = s.running c
        · subst ha
          simp only [↓reduceIte] at hfound
          exact hnext hfound
        · simp only [ha, ↓reduceIte] at hfound
          exact ih c asid' hfound
      · rw [Function.update_of_ne hc] at hfound
        exact ih c' asid' hfound
    | @shootdownStep _ _ asid page hshoot =>
      obtain ⟨htab_ne, hbase, hbytes, hentry, htlb_ne, htlb_eq, -⟩ := hshoot
      intro c' asid' page' mapping' hfound
      dsimp only at hfound
      by_cases hkey : (asid', page') = (asid, page)
      · rw [hkey] at hfound
        rw [htlb_eq c'] at hfound
        simp at hfound
      · have heq := htlb_ne c' (asid', page') hkey
        rw [heq] at hfound
        by_cases hasid : asid' = asid
        · have hpage_ne : page' ≠ page := fun heq => hkey (by rw [hasid, heq])
          rw [hasid] at hfound
          have hold := ih c' asid hfound
          rw [hasid]
          have haddr_eq : (s'.tables asid).entryAddress page' =
              (s.tables asid).entryAddress page' := by
            unfold PageTable.entryAddress
            rw [hbase, hbytes]
          have haddr_ne : (s.tables asid).entryAddress page' ≠
              (s.tables asid).entryAddress page := by
            intro heqaddr
            exact hpage_ne (entryAddress_injective (s.tables asid) heqaddr)
          have hentry_eq := hentry ((s.tables asid).entryAddress page') haddr_ne
          have hlookup_eq : (s'.tables asid).lookup page' =
              (s.tables asid).lookup page' := by
            unfold PageTable.lookup
            rw [haddr_eq]
            exact hentry_eq
          rw [hlookup_eq]
          exact hold
        · have htab_eq := htab_ne asid' hasid
          have hold := ih c' asid' hfound
          rw [htab_eq]
          exact hold
    | @switchStep _ _ c _ hswitch =>
      obtain ⟨htab, -, htlb_ne, hflush⟩ := hswitch
      intro c' asid' page' mapping' hfound
      dsimp only at hfound
      by_cases hc : c' = c
      · rw [hc] at hfound
        cases hflush with
        | inl hflushed =>
          rw [hflushed] at hfound
          simp at hfound
        | inr hkept =>
          rw [hkept] at hfound
          have hold := ih c asid' hfound
          rw [htab]
          exact hold
      · have htlb_eq := htlb_ne c' hc
        rw [htlb_eq] at hfound
        have hold := ih c' asid' hfound
        rw [htab]
        exact hold

/-- **Consistency of translation lookaside buffers under shootdown.** On a machine with
`nCores` cores, `bits` offset bits, one page table per address-space identifier and one TLB
per core whose entries are tagged by identifier and page, consider the states reachable from
a state with empty TLBs by three kinds of step: a translation step, in which one core runs
`translate` on its running identifier's table and its entries tagged with that identifier,
which then hold the cache `translate` returns; a shootdown step, in which the entry of one
page in one identifier's table may change and, in the same step, the entry tagged with that
identifier and page is removed from every core's TLB, nothing else changing; and a
context-switch step, in which one core switches to an identifier and either flushes its TLB
or keeps it, nothing else changing. Every such state satisfies `Agrees`: every cached entry
on every core equals the mapping of its page's entry in the table of its identifier, and
that entry is valid and present. Hence, on every core, `translate` through the entries
tagged with the running identifier returns `Except.map` of `walk` on that identifier's
table, with the translated address.

Source: R. H. Arpaci-Dusseau and A. C. Arpaci-Dusseau, *Operating Systems: Three Easy
Pieces*, v1.10, Chapter 19, `https://pages.cs.wisc.edu/~remzi/OSTEP/vm-tlbs.pdf` (the TLB as
a cache of translations, miss handling, and §19.5 context switches). The source does not
state the shootdown discipline or the invariant. -/
public theorem tlb_shootdown_consistency {nCores bits : Nat} {s : System nCores}
    (hreach : Reachable bits s) :
    s.Agrees ∧
      ∀ (c : Fin nCores) (access : Access) (address : Nat),
        (translate (s.tables (s.running c)) (s.slice c) bits access address).1 =
          Except.map (fun m : Mapping => m.frame * pageSize bits + offset bits address)
            (walk (s.tables (s.running c)) access (vpn bits address))
    := by
  have hag := reachable_agrees hreach
  refine ⟨hag, fun c access address => translate_fst_eq _ _ _ _ _ (hag c (s.running c))⟩

end Cslib.Semantics.PagedAddressTranslation

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.NormNum.Ineq

/-!
# Prime intervals between squares for small parameters

A prime strictly between the squares of `a + 3` and `a + 4` works for every
`n` from `a` through `a + 3`. The last block stops at 1023.
-/

namespace MetaMathlibExt.PrimeIntervals

private def Covers (a b : ℕ) : Prop :=
  ∀ n : ℕ, a ≤ n → n ≤ b → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 4) ^ 2

private theorem block {a b : ℕ} (p : ℕ)
    (hp : p.Prime ∧ b ^ 2 < p ∧ p < (a + 4) ^ 2) : Covers a b := by
  intro n ha hb
  exact ⟨p, hp.1, lt_of_le_of_lt (Nat.pow_le_pow_left hb _) hp.2.1,
    lt_of_lt_of_le hp.2.2 (Nat.pow_le_pow_left (Nat.add_le_add_right ha _) _)⟩

private theorem join {a b : ℕ} (m : ℕ) (left : Covers a m) (right : Covers (m + 1) b) :
    Covers a b := by
  intro n ha hb
  rcases Nat.lt_or_ge m n with h | h
  · exact right n h hb
  · exact left n ha h

private theorem through65 : Covers 2 65 := by
  refine join 5 (block 29 (by norm_num)) ?_
  refine join 9 (block 83 (by norm_num)) ?_
  refine join 13 (block 173 (by norm_num)) ?_
  refine join 17 (block 293 (by norm_num)) ?_
  refine join 21 (block 443 (by norm_num)) ?_
  refine join 25 (block 631 (by norm_num)) ?_
  refine join 29 (block 853 (by norm_num)) ?_
  refine join 33 (block 1091 (by norm_num)) ?_
  refine join 37 (block 1373 (by norm_num)) ?_
  refine join 41 (block 1693 (by norm_num)) ?_
  refine join 45 (block 2027 (by norm_num)) ?_
  refine join 49 (block 2411 (by norm_num)) ?_
  refine join 53 (block 2819 (by norm_num)) ?_
  refine join 57 (block 3251 (by norm_num)) ?_
  refine join 61 (block 3727 (by norm_num)) ?_
  exact block 4229 (by norm_num)

private theorem through129 : Covers 66 129 := by
  refine join 69 (block 4783 (by norm_num)) ?_
  refine join 73 (block 5333 (by norm_num)) ?_
  refine join 77 (block 5939 (by norm_num)) ?_
  refine join 81 (block 6563 (by norm_num)) ?_
  refine join 85 (block 7229 (by norm_num)) ?_
  refine join 89 (block 7927 (by norm_num)) ?_
  refine join 93 (block 8663 (by norm_num)) ?_
  refine join 97 (block 9413 (by norm_num)) ?_
  refine join 101 (block 10211 (by norm_num)) ?_
  refine join 105 (block 11027 (by norm_num)) ?_
  refine join 109 (block 11887 (by norm_num)) ?_
  refine join 113 (block 12781 (by norm_num)) ?_
  refine join 117 (block 13691 (by norm_num)) ?_
  refine join 121 (block 14653 (by norm_num)) ?_
  refine join 125 (block 15629 (by norm_num)) ?_
  exact block 16649 (by norm_num)

private theorem through193 : Covers 130 193 := by
  refine join 133 (block 17707 (by norm_num)) ?_
  refine join 137 (block 18773 (by norm_num)) ?_
  refine join 141 (block 19889 (by norm_num)) ?_
  refine join 145 (block 21031 (by norm_num)) ?_
  refine join 149 (block 22229 (by norm_num)) ?_
  refine join 153 (block 23417 (by norm_num)) ?_
  refine join 157 (block 24659 (by norm_num)) ?_
  refine join 161 (block 25931 (by norm_num)) ?_
  refine join 165 (block 27239 (by norm_num)) ?_
  refine join 169 (block 28571 (by norm_num)) ?_
  refine join 173 (block 29947 (by norm_num)) ?_
  refine join 177 (block 31333 (by norm_num)) ?_
  refine join 181 (block 32771 (by norm_num)) ?_
  refine join 185 (block 34231 (by norm_num)) ?_
  refine join 189 (block 35729 (by norm_num)) ?_
  exact block 37253 (by norm_num)

private theorem through257 : Covers 194 257 := by
  refine join 197 (block 38821 (by norm_num)) ?_
  refine join 201 (block 40423 (by norm_num)) ?_
  refine join 205 (block 42043 (by norm_num)) ?_
  refine join 209 (block 43691 (by norm_num)) ?_
  refine join 213 (block 45377 (by norm_num)) ?_
  refine join 217 (block 47093 (by norm_num)) ?_
  refine join 221 (block 48847 (by norm_num)) ?_
  refine join 225 (block 50627 (by norm_num)) ?_
  refine join 229 (block 52453 (by norm_num)) ?_
  refine join 233 (block 54293 (by norm_num)) ?_
  refine join 237 (block 56171 (by norm_num)) ?_
  refine join 241 (block 58099 (by norm_num)) ?_
  refine join 245 (block 60029 (by norm_num)) ?_
  refine join 249 (block 62003 (by norm_num)) ?_
  refine join 253 (block 64013 (by norm_num)) ?_
  exact block 66067 (by norm_num)

private theorem through321 : Covers 258 321 := by
  refine join 261 (block 68141 (by norm_num)) ?_
  refine join 265 (block 70229 (by norm_num)) ?_
  refine join 269 (block 72367 (by norm_num)) ?_
  refine join 273 (block 74531 (by norm_num)) ?_
  refine join 277 (block 76733 (by norm_num)) ?_
  refine join 281 (block 78977 (by norm_num)) ?_
  refine join 285 (block 81233 (by norm_num)) ?_
  refine join 289 (block 83537 (by norm_num)) ?_
  refine join 293 (block 85853 (by norm_num)) ?_
  refine join 297 (block 88211 (by norm_num)) ?_
  refine join 301 (block 90617 (by norm_num)) ?_
  refine join 305 (block 93047 (by norm_num)) ?_
  refine join 309 (block 95483 (by norm_num)) ?_
  refine join 313 (block 97973 (by norm_num)) ?_
  refine join 317 (block 100493 (by norm_num)) ?_
  exact block 103043 (by norm_num)

private theorem through385 : Covers 322 385 := by
  refine join 325 (block 105649 (by norm_num)) ?_
  refine join 329 (block 108247 (by norm_num)) ?_
  refine join 333 (block 110899 (by norm_num)) ?_
  refine join 337 (block 113591 (by norm_num)) ?_
  refine join 341 (block 116293 (by norm_num)) ?_
  refine join 345 (block 119027 (by norm_num)) ?_
  refine join 349 (block 121843 (by norm_num)) ?_
  refine join 353 (block 124633 (by norm_num)) ?_
  refine join 357 (block 127453 (by norm_num)) ?_
  refine join 361 (block 130337 (by norm_num)) ?_
  refine join 365 (block 133241 (by norm_num)) ?_
  refine join 369 (block 136163 (by norm_num)) ?_
  refine join 373 (block 139133 (by norm_num)) ?_
  refine join 377 (block 142151 (by norm_num)) ?_
  refine join 381 (block 145177 (by norm_num)) ?_
  exact block 148229 (by norm_num)

private theorem through449 : Covers 386 449 := by
  refine join 389 (block 151337 (by norm_num)) ?_
  refine join 393 (block 154459 (by norm_num)) ?_
  refine join 397 (block 157627 (by norm_num)) ?_
  refine join 401 (block 160807 (by norm_num)) ?_
  refine join 405 (block 164039 (by norm_num)) ?_
  refine join 409 (block 167309 (by norm_num)) ?_
  refine join 413 (block 170579 (by norm_num)) ?_
  refine join 417 (block 173891 (by norm_num)) ?_
  refine join 421 (block 177257 (by norm_num)) ?_
  refine join 425 (block 180629 (by norm_num)) ?_
  refine join 429 (block 184043 (by norm_num)) ?_
  refine join 433 (block 187507 (by norm_num)) ?_
  refine join 437 (block 190979 (by norm_num)) ?_
  refine join 441 (block 194483 (by norm_num)) ?_
  refine join 445 (block 198031 (by norm_num)) ?_
  exact block 201611 (by norm_num)

private theorem through513 : Covers 450 513 := by
  refine join 453 (block 205211 (by norm_num)) ?_
  refine join 457 (block 208877 (by norm_num)) ?_
  refine join 461 (block 212557 (by norm_num)) ?_
  refine join 465 (block 216233 (by norm_num)) ?_
  refine join 469 (block 219971 (by norm_num)) ?_
  refine join 473 (block 223747 (by norm_num)) ?_
  refine join 477 (block 227531 (by norm_num)) ?_
  refine join 481 (block 231367 (by norm_num)) ?_
  refine join 485 (block 235231 (by norm_num)) ?_
  refine join 489 (block 239137 (by norm_num)) ?_
  refine join 493 (block 243073 (by norm_num)) ?_
  refine join 497 (block 247031 (by norm_num)) ?_
  refine join 501 (block 251003 (by norm_num)) ?_
  refine join 505 (block 255043 (by norm_num)) ?_
  refine join 509 (block 259099 (by norm_num)) ?_
  exact block 263171 (by norm_num)

private theorem through577 : Covers 514 577 := by
  refine join 517 (block 267299 (by norm_num)) ?_
  refine join 521 (block 271451 (by norm_num)) ?_
  refine join 525 (block 275641 (by norm_num)) ?_
  refine join 529 (block 279847 (by norm_num)) ?_
  refine join 533 (block 284093 (by norm_num)) ?_
  refine join 537 (block 288383 (by norm_num)) ?_
  refine join 541 (block 292693 (by norm_num)) ?_
  refine join 545 (block 297049 (by norm_num)) ?_
  refine join 549 (block 301403 (by norm_num)) ?_
  refine join 553 (block 305821 (by norm_num)) ?_
  refine join 557 (block 310273 (by norm_num)) ?_
  refine join 561 (block 314723 (by norm_num)) ?_
  refine join 565 (block 319237 (by norm_num)) ?_
  refine join 569 (block 323767 (by norm_num)) ?_
  refine join 573 (block 328331 (by norm_num)) ?_
  exact block 332933 (by norm_num)

private theorem through641 : Covers 578 641 := by
  refine join 581 (block 337583 (by norm_num)) ?_
  refine join 585 (block 342233 (by norm_num)) ?_
  refine join 589 (block 346933 (by norm_num)) ?_
  refine join 593 (block 351653 (by norm_num)) ?_
  refine join 597 (block 356441 (by norm_num)) ?_
  refine join 601 (block 361211 (by norm_num)) ?_
  refine join 605 (block 366029 (by norm_num)) ?_
  refine join 609 (block 370883 (by norm_num)) ?_
  refine join 613 (block 375773 (by norm_num)) ?_
  refine join 617 (block 380707 (by norm_num)) ?_
  refine join 621 (block 385657 (by norm_num)) ?_
  refine join 625 (block 390647 (by norm_num)) ?_
  refine join 629 (block 395657 (by norm_num)) ?_
  refine join 633 (block 400703 (by norm_num)) ?_
  refine join 637 (block 405781 (by norm_num)) ?_
  exact block 410899 (by norm_num)

private theorem through705 : Covers 642 705 := by
  refine join 645 (block 416071 (by norm_num)) ?_
  refine join 649 (block 421207 (by norm_num)) ?_
  refine join 653 (block 426421 (by norm_num)) ?_
  refine join 657 (block 431657 (by norm_num)) ?_
  refine join 661 (block 436957 (by norm_num)) ?_
  refine join 665 (block 442229 (by norm_num)) ?_
  refine join 669 (block 447569 (by norm_num)) ?_
  refine join 673 (block 452953 (by norm_num)) ?_
  refine join 677 (block 458333 (by norm_num)) ?_
  refine join 681 (block 463763 (by norm_num)) ?_
  refine join 685 (block 469229 (by norm_num)) ?_
  refine join 689 (block 474737 (by norm_num)) ?_
  refine join 693 (block 480287 (by norm_num)) ?_
  refine join 697 (block 485819 (by norm_num)) ?_
  refine join 701 (block 491417 (by norm_num)) ?_
  exact block 497041 (by norm_num)

private theorem through769 : Covers 706 769 := by
  refine join 709 (block 502687 (by norm_num)) ?_
  refine join 713 (block 508373 (by norm_num)) ?_
  refine join 717 (block 514093 (by norm_num)) ?_
  refine join 721 (block 519863 (by norm_num)) ?_
  refine join 725 (block 525641 (by norm_num)) ?_
  refine join 729 (block 531457 (by norm_num)) ?_
  refine join 733 (block 537307 (by norm_num)) ?_
  refine join 737 (block 543187 (by norm_num)) ?_
  refine join 741 (block 549089 (by norm_num)) ?_
  refine join 745 (block 555029 (by norm_num)) ?_
  refine join 749 (block 561019 (by norm_num)) ?_
  refine join 753 (block 567011 (by norm_num)) ?_
  refine join 757 (block 573101 (by norm_num)) ?_
  refine join 761 (block 579133 (by norm_num)) ?_
  refine join 765 (block 585251 (by norm_num)) ?_
  exact block 591377 (by norm_num)

private theorem through833 : Covers 770 833 := by
  refine join 773 (block 597539 (by norm_num)) ?_
  refine join 777 (block 603731 (by norm_num)) ?_
  refine join 781 (block 609979 (by norm_num)) ?_
  refine join 785 (block 616229 (by norm_num)) ?_
  refine join 789 (block 622529 (by norm_num)) ?_
  refine join 793 (block 628861 (by norm_num)) ?_
  refine join 797 (block 635249 (by norm_num)) ?_
  refine join 801 (block 641623 (by norm_num)) ?_
  refine join 805 (block 648029 (by norm_num)) ?_
  refine join 809 (block 654491 (by norm_num)) ?_
  refine join 813 (block 660973 (by norm_num)) ?_
  refine join 817 (block 667501 (by norm_num)) ?_
  refine join 821 (block 674057 (by norm_num)) ?_
  refine join 825 (block 680633 (by norm_num)) ?_
  refine join 829 (block 687277 (by norm_num)) ?_
  exact block 693943 (by norm_num)

private theorem through897 : Covers 834 897 := by
  refine join 837 (block 700571 (by norm_num)) ?_
  refine join 841 (block 707293 (by norm_num)) ?_
  refine join 845 (block 714029 (by norm_num)) ?_
  refine join 849 (block 720829 (by norm_num)) ?_
  refine join 853 (block 727613 (by norm_num)) ?_
  refine join 857 (block 734471 (by norm_num)) ?_
  refine join 861 (block 741337 (by norm_num)) ?_
  refine join 865 (block 748249 (by norm_num)) ?_
  refine join 869 (block 755171 (by norm_num)) ?_
  refine join 873 (block 762187 (by norm_num)) ?_
  refine join 877 (block 769147 (by norm_num)) ?_
  refine join 881 (block 776173 (by norm_num)) ?_
  refine join 885 (block 783227 (by norm_num)) ?_
  refine join 889 (block 790327 (by norm_num)) ?_
  refine join 893 (block 797473 (by norm_num)) ?_
  exact block 804611 (by norm_num)

private theorem through961 : Covers 898 961 := by
  refine join 901 (block 811819 (by norm_num)) ?_
  refine join 905 (block 819029 (by norm_num)) ?_
  refine join 909 (block 826283 (by norm_num)) ?_
  refine join 913 (block 833593 (by norm_num)) ?_
  refine join 917 (block 840907 (by norm_num)) ?_
  refine join 921 (block 848251 (by norm_num)) ?_
  refine join 925 (block 855641 (by norm_num)) ?_
  refine join 929 (block 863047 (by norm_num)) ?_
  refine join 933 (block 870491 (by norm_num)) ?_
  refine join 937 (block 877997 (by norm_num)) ?_
  refine join 941 (block 885487 (by norm_num)) ?_
  refine join 945 (block 893029 (by norm_num)) ?_
  refine join 949 (block 900607 (by norm_num)) ?_
  refine join 953 (block 908213 (by norm_num)) ?_
  refine join 957 (block 915851 (by norm_num)) ?_
  exact block 923539 (by norm_num)

private theorem through1023 : Covers 962 1023 := by
  refine join 965 (block 931237 (by norm_num)) ?_
  refine join 969 (block 938963 (by norm_num)) ?_
  refine join 973 (block 946733 (by norm_num)) ?_
  refine join 977 (block 954539 (by norm_num)) ?_
  refine join 981 (block 962363 (by norm_num)) ?_
  refine join 985 (block 970231 (by norm_num)) ?_
  refine join 989 (block 978149 (by norm_num)) ?_
  refine join 993 (block 986053 (by norm_num)) ?_
  refine join 997 (block 994013 (by norm_num)) ?_
  refine join 1001 (block 1002017 (by norm_num)) ?_
  refine join 1005 (block 1010033 (by norm_num)) ?_
  refine join 1009 (block 1018091 (by norm_num)) ?_
  refine join 1013 (block 1026197 (by norm_num)) ?_
  refine join 1017 (block 1034309 (by norm_num)) ?_
  refine join 1021 (block 1042451 (by norm_num)) ?_
  exact block 1046557 (by norm_num)

/-- For every natural number `2 ≤ n < 1024`, a prime lies strictly between
`n²` and `(n + 4)²`. -/
public theorem exists_prime_between_sq_add_four (n : ℕ) (hn : 2 ≤ n) (hn' : n < 1024) :
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 4) ^ 2 := by
  suffices h : Covers 2 1023 from h n hn (Nat.le_of_lt_succ hn')
  refine join 65 through65 ?_
  refine join 129 through129 ?_
  refine join 193 through193 ?_
  refine join 257 through257 ?_
  refine join 321 through321 ?_
  refine join 385 through385 ?_
  refine join 449 through449 ?_
  refine join 513 through513 ?_
  refine join 577 through577 ?_
  refine join 641 through641 ?_
  refine join 705 through705 ?_
  refine join 769 through769 ?_
  refine join 833 through833 ?_
  refine join 897 through897 ?_
  refine join 961 through961 ?_
  exact through1023

end MetaMathlibExt.PrimeIntervals

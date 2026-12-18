# Palindromic lists and reversal

Let $A$ be any set. Call the empty list and every singleton list over $A$ palindromes, and close these cases under adjoining the same element of $A$ at both ends. A finite list $L$ over $A$ belongs to this inductively generated class if and only if reversing the order of its entries gives $L$ itself.

## Sources

- Mathlib, [`List.Palindrome.iff_reverse_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/List/Palindrome.lean#L36-L64).

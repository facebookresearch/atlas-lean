# Removing repeated list entries from the front

With decidable equality, to remove repetitions from a list starting with $a$, first remove repetitions from its tail. If that tail result contains $a$, return it unchanged; otherwise prepend $a$ to it.

## Idea

This keeps the last occurrence of each value. Applied to $(a,b,a)$ with distinct $a,b$, it produces $(b,a)$.

## Statements

- [Removing repeated list entries from the front (`List.dedup_cons'`)](removing-repeated-list-entries-from-the-front.md).

# Insertion without an extra copy

With decidable equality, inserting a value into a multiset without repetition leaves the multiset unchanged if it already contains that value, and adds one occurrence otherwise.

## Idea

This avoids creating a new repeat; it does not remove repeats already present in the input.

## Statements

- [Insertion without an extra copy (`Multiset.ndinsert`)](insertion-without-an-extra-copy.md).

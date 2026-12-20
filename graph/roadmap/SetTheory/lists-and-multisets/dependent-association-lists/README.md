# Dependent association lists

An association list for a family of types $B$ on a key type $A$ consists of a list of pairs $(a,b)$ with $b$ in $B(a)$, together with the condition that the keys are all distinct.

## Idea

Different keys may require different types of value. For example, a flag can take a Boolean and a counter a natural number in one list.

## Statements

- [Dependent association lists (`AList`)](dependent-association-lists.md).

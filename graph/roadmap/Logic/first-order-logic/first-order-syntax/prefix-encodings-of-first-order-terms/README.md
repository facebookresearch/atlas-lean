# Prefix encodings of first-order terms

A term in a first-order language is encoded as a finite list whose entries are either variable names or function symbols tagged with their arities. A variable is encoded by its single variable entry. An application is encoded by the entry for its function symbol followed by the encodings of its arguments in increasing order of argument position.

## Idea

The arity says how many subterms follow a function symbol. In particular, the encoding of a constant ends immediately after its symbol.

## Statements

- [Writing a term as a string of symbols](writing-a-term-as-a-string-of-symbols.md) (`FirstOrder.Language.Term.listEncode`).

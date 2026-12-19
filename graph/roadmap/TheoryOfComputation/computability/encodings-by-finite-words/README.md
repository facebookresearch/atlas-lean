# Encodings by finite words

An encoding of a type $X$ over an alphabet $A$ gives each $x\in X$ a finite word and assigns each finite word either an element of $X$ or no value. Decoding the word assigned to $x$ must return $x$. The alphabet itself need not be finite.

## Idea

The decoder must handle every genuine code correctly, but the definition does not require every word to be a genuine code.

## Statements

- [Encoding with a partial decoder](encoding-with-a-partial-decoder.md) (`Computability.Encoding`)

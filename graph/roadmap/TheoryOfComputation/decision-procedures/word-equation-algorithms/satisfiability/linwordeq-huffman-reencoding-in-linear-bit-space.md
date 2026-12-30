# LinWordEq can re-encode equations in linear bit space

Fix a uniquely decodable input code for which validity, the boundaries of the symbols and the tags that tell letters from variables can be computed in linear bit space. The Huffman coding of a string given in this code can be computed in work space linear in the number of **bits** of that input. The Huffman weights are the letter frequencies, not the input codeword lengths. For the empty string no codewords are needed; a sole letter can use a one-bit codeword, so the number of occurrences is not lost.

For a LinWordEq subprocedure transforming $U=V$ to $U'=V'$, let $b$ and $b'$ be their respective bit sizes when the letters are encoded by the Huffman code for their own equation and variables retain their input codes. The subprocedure, including the change to the new Huffman code, can be implemented in $O(b+b')$ bits of work space. The source does not instead charge $U'=V'$ using the old code: a letter rare in the old equation can be popped at many variable occurrences, so preserving its long codeword throughout the operation is not the claimed bound. The linear-space block subprocedure need not write the lengths of popped runs as ordinary binary integers: it uses symbolic lengths and a Diophantine satisfiability test for the guessed coincidences of maximal-block lengths.

## Depends on

- [Ordinary word equation](../../string-constraints-and-word-equations/ordinary-word-equations/word-eq.md)
- [Huffman codec](../../../../InformationTheory/source-coding/lossless-codec-instances/encoding.md)
- [LinWordEq compression transports solutions](linwordeq-compression-transports-solutions.md)

## Expansion

Separate the linear-bit-space construction of a Huffman code from the bound on a transition that changes the code. For the block-compression case of the transition, isolate the symbolic representation of popped block lengths, the constraints on guessed equal lengths, and the linear-bit-space satisfiability test used to verify them. Lemma 5 cites the earlier block-compression implementation; the endpoint bound of Lemma 6 also accounts for changing the letter codes.

## Sources

- Artur Jeż, "Word Equations in Nondeterministic Linear Space", ICALP 2017, LIPIcs 80, Article 95, https://doi.org/10.4230/LIPIcs.ICALP.2017.95, Section 2, the encoding convention, Lemma 5 and its preceding block implementation description, Lemma 6 and the following transition bound (pp. 95:2, 95:4–95:5), and Section 3.3 (p. 95:12).

# No split-code XOR evaluator for bounded NAND programs

Let $n≥2$ be the number of Boolean
data pins and let the permitted number $s$ of two-input NAND gates be at least one. Assign any
$k$-bit description to each one-output NAND circuit with at most $s$ gates, independently of
its data. For every proposed one-output evaluator over binary XOR and the two Boolean constants,
there is a permitted program and a data word on which evaluation of the concatenated description
and data gives the wrong bit. In fact a single NAND gate suffices; unused data pins are allowed.
No behavior is required on words outside the encoder's image.

## Sources

- Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The obstruction for data-independent descriptions and a bounded NAND program is proved here.

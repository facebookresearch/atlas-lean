# Short descriptions for NAND-computable functions

Suppose a Boolean function on $n$
inputs with $m$ outputs is computed by a binary NAND circuit using at most $s$ gates, where
$s ≥ 2$, $n ≤ 2s$, and $m ≤ s$. There is a bit payload of length at most $9s\lceil\log_2
s\rceil$ that, given the input, gate and output counts, decodes to a circuit computing that
function.

## Sources

- Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The existence of a short decodable payload for the specified bounded circuits is proved here.

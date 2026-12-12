# Word Assignment

The word assignment of the rows `u` to the `k` variables: the word over the
tuple alphabet whose length is the maximum length of every row of `u` (rows
with index `k` or more included; `0` when `u` is empty), and whose `i`-th
letter assigns to each variable `j` the `i`-th letter of row `j` when that row
exists and has one, and padding otherwise. So shorter rows are padded with `#`
at the end, a missing row reads as all padding, and a row with index `k` or
more contributes only to the length: with `k = 1` and rows `[[], [some a]]`
the result is one all-padding letter.

## Remarks

The source defines the word assignment only for an assignment of one word to each variable. H. Frenkel and S. Sheinvald, "Realizable and Context-Free Hyperlanguages" (GandALF 2022, EPTCS 370, pp. 114–130, doi:[10.4204/EPTCS.370.8](https://doi.org/10.4204/EPTCS.370.8); Section 2, the paragraph after Definition 1, used in Definition 13) write: "Let $\mathcal{L}$ be a language. We represent an assignment $v : X \to \mathcal{L}$ as a word assignment $w_v$, which is a word over the alphabet $(\Sigma \cup \{\#\})^X$ (that is, assignments from $X$ to $(\Sigma \cup \{\#\})^*$), where the $i$'th letter of $w_v$ represents the $k$ $i$'th letters of the words $v(x_1), \dots, v(x_k)$ (in case that the words are not of equal length, we "pad" the end of the shorter words with $\#$-symbols)." When `u` has exactly one row for each of the `k` variables, row `j` holding the word assigned to the variable $x_{j+1}$, the definition above gives this word assignment.

# Whole-array counting fold on zeros and ones

Let $a$ be a finite array of integers, let $|a|$ be its length, and let $z$ be an integer. Write $B(a,z)$ for the first fold equality in the proof of Theorem 2 of Daca, Henzinger and Kupriyanov:

$$
\operatorname{fold}_a\bigl((0,0),F\bigr)=(|a|,z).
$$

The pair gives the index and the counter, in that order. For the current element $e$ and counter $c_1$, the two branches of $F$ are

$$
e=0\;\Rightarrow\;\mathsf{skip},\qquad
e=1\;\Rightarrow\;c_1\mathrel{+}=1.
$$

If neither branch applies, the implicit branch breaks. The equality requires the final index to be the array length and the final counter to be $z$.

## Depends on

- [Array folds logic](array-folds-logic.md)

## Proof depends on

None.

## Sources

- Przemysław Daca, Thomas A. Henzinger and Andrey Kupriyanov, [“Array Folds Logic”](https://doi.org/10.1007/978-3-319-41540-6_13), CAV 2016, pp. 230–248, §§2.1–2.2 (fold syntax and semantics) and 4.1, proof of Theorem 2, first fold in the display. [Author version, p. 14](https://arxiv.org/pdf/1603.06850v3#page=14).

# Encoding size of a linear program

Consider a linear program in standard equality form, $\min\{c^\top x : A x = b,\ x \ge 0\}$, with an integer $m \times n$ matrix $A$, $m, n \ge 1$, and integer vectors $b \in \mathbb{Z}^m$, $c \in \mathbb{Z}^n$ (rational data reduce to this case by clearing denominators; the sizes below are taken of the integer data). The *size* of an integer is $\mathrm{size}(k) = 1 + \lceil \log_2(|k| + 1) \rceil$, one sign bit and the magnitude bits, so that $\mathrm{size}(0) = 1$. The size of a vector or matrix is the sum of the sizes of its entries, and the size of the linear program is

$$\mathrm{size}(LP) = \mathrm{size}(A) + \mathrm{size}(b) + \mathrm{size}(c).$$

The more convenient measure

$$L = \mathrm{size}(\det_{\max}) + \mathrm{size}(b_{\max}) + \mathrm{size}(c_{\max}) + m + n$$

uses $\det_{\max} = \max_{A'} |\det A'|$ over the square submatrices $A'$ of $A$, including the submatrix of order zero, whose determinant is $1$ (so $\det_{\max} \ge 1$), and $b_{\max} = \max_i |b_i|$ and $c_{\max} = \max_j |c_j|$.

The encoding-size data of $(A, b, c)$ consist of $\mathrm{size}(A)$, $\mathrm{size}(b)$, $\mathrm{size}(c)$, $\det_{\max}$, $b_{\max}$, $c_{\max}$, $\mathrm{size}(LP)$ and $L$, together with the accompanying real [linear program](../linear-programming/linear-program.md) in inequality form that maximizes $-c^\top x$ subject to $A x \le b$, $-A x \le -b$ and $x \ge 0$; the sizes are those of the original integer data, not of this doubled system.

## Sources

- M. X. Goemans, *Linear Programming*, lecture notes for 18.415/6.854 Advanced Algorithms, MIT, October 1994, <https://www.cs.cmu.edu/afs/cs/user/glmiller/public/Scientific-Computing/F-11/RelatedWork/Goemans-LP-notes.pdf>, Section 11.1, Definitions 6 and 7 (p. LP-19).

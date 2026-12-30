# Strict descent and reconstruction for a diagonal conic

Consider the recursive step for $x^2-dy^2=nz^2$, with integers $d \ne 0$ and $n$ satisfying
$|d|<|n|$. Let $u$ be a centered residue representative, $2|u|\le |n|$, and write
$u^2-d=nt_1t_2^2\ne0$. Then $|t_1|<|n|$. A nonzero integer solution
$(x,y,z)$ to $x^2-dy^2=t_1z^2$ lifts to the nonzero solution
$(ux+dy,uy+x,t_1t_2z)$ for the original parameter $n$.

## Sources

- A. Sutherland, [*18.782 Introduction to Arithmetic Geometry*, Lecture 2](https://math.mit.edu/classes/18.782/2013fa/LectureNotes2.pdf), Fall 2013, §2.3, pp. 3–4, `Solve` steps 6–7 and their correctness argument. Sutherland assumes $d, n, t_1$ are square-free; the general case without square-freeness and preservation of a nonzero solution under the lift are derived here.

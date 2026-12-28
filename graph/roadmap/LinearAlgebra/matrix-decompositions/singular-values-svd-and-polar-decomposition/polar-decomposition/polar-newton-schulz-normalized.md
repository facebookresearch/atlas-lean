# Polar Newton Schulz normalized

Dividing a nonzero real matrix with a compact SVD by its Frobenius norm puts every positive
singular value in $(0,1]$ and preserves its canonical polar factor. The cubic Newton–Schulz
iteration started from this normalized matrix converges to the original canonical factor.
The compact SVD has the form $G = U \operatorname{diag}(s) V^T$, where $U$ and $V$ have
orthonormal columns and all $s_i$ are strictly positive.

## Sources

- As credited on the ATLAS roadmap, the singular-value reduction is a claim of [N. Amsel, D. Persson, C. Musco and R. M. Gower, *The Polar Express* (arXiv:2505.16932v5, §2) (not read; unverified)](<https://arxiv.org/abs/2505.16932v5>). The Frobenius bound and normalized result are proved here.

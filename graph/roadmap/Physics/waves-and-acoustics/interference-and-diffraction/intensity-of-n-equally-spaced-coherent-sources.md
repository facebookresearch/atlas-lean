# Intensity of N equally spaced coherent sources

$N$ coherent unit-amplitude sources whose phases advance by $\varphi$ from one to the next give the resultant intensity $\sin^2(N\varphi/2)/\sin^2(\varphi/2)$: it equals $N^2$ at $\varphi\in2\pi\mathbb Z$, vanishes at the other multiples of $2\pi/N$, and averages to $N$.

For an integer $N\ge1$ and real $\varphi$ let $I_N(\varphi) = \left|\sum_{k=0}^{N-1}e^{ik\varphi}\right|^2$. Then

$$I_N(\varphi) = \frac{\sin^2(N\varphi/2)}{\sin^2(\varphi/2)}\quad(\varphi\notin2\pi\mathbb Z),\qquad I_N(\varphi) = N^2\quad(\varphi\in2\pi\mathbb Z).$$

$I_N(\varphi) = 0$ exactly when $\varphi = 2\pi j/N$ with $j\in\mathbb Z\setminus N\mathbb Z$, and $\frac1{2\pi}\int_0^{2\pi}I_N = N$. For $N = 2$, $I_2 = 2+2\cos\varphi$; for two amplitudes $A_1,A_2\ge0$ the intensity is $A_1^2+A_2^2+2A_1A_2\cos\varphi$. In the far field of sources spaced $d$ along a line, at angle $\theta$ from the normal, wavelength $\lambda$ and intrinsic phase step $\alpha$, $\varphi = 2\pi d\sin\theta/\lambda+\alpha$.

## Expansion

For $\varphi\notin2\pi\mathbb Z$, sum the geometric series, $\sum_{k<N}e^{ik\varphi} = (e^{iN\varphi}-1)/(e^{i\varphi}-1)$, and use $|e^{i\psi}-1| = 2|\sin(\psi/2)|$. For $\varphi\in2\pi\mathbb Z$ every term is $1$ and the sum is $N$. The mean value is $N$ because the cross terms $e^{i(k-l)\varphi}$ with $k\ne l$ integrate to zero: incoherent sources add intensities.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Secs. 29-4 and 29-5: [Chapter 29](https://www.feynmanlectures.caltech.edu/I_29.html).
- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Sec. 30-1: [Chapter 30](https://www.feynmanlectures.caltech.edu/I_30.html).

# A count-window error bound for encoder velocity

One count divided by the sampling interval bounds the error in a two-sample estimate of mean angular speed.

## Model

An ideal incremental encoder has $N\geq1$ decoded counts per mechanical revolution. Count **after** quadrature decoding, and let $\Delta=2\pi/N$ radians. Suppose two positions $\theta_0,\theta_1$ on the unwrapped shaft angle are measured $h>0$ seconds apart, with decoded integer counts $c_j$ converted to angles $q_j=\Delta c_j$ by nearest-count readout, so $|q_j-\theta_j|\leq\Delta/2$. There are no missed counts or ambiguous counter wraps. The estimate $\widehat\omega=(q_1-q_0)/h$ of the **interval-average** speed $\bar\omega=(\theta_1-\theta_0)/h$ satisfies

$$
|\widehat\omega-\bar\omega|\leq \frac{\Delta}{h}=\frac{2\pi}{Nh}.
$$

**Derivation.** The difference is $(e_1-e_0)/h$, where $e_j=q_j-\theta_j$. Apply the triangle inequality and the two half-count bounds. No distribution or independence assumption is needed. For $N=4096$ and $h=0.01$ seconds, one count per window is about $0.1534$ radians per second. Shortening the window increases this worst-case error; lengthening it changes the time interval being averaged. Neither choice alone bounds error relative to the instantaneous speed at the end of the window.

## Depends on

- [Fixed-window incremental encoder speed estimate](fixed-window-incremental-encoder-speed-estimate.md)
- [In-range quantization error](../../../Analysis/numerical-analysis/interval-arithmetic-and-certified-computation/saturating-round-half-up-quantization/abs-quantize-sub-le-of-mem-icc.md) gives the half-count premise for nearest-count readout without clipping. The bound itself permits either choice at a tie.

## Proof depends on

- [Calibrated encoder angles and window estimate](fixed-window-incremental-encoder-speed-estimate.md); from these formulas the proof uses the triangle inequality.

## Sources

- R. J. E. Merry, M. J. G. van de Molengraft and M. Steinbuch, [“Velocity and Acceleration Estimation for Optical Incremental Encoders”](https://folk.ntnu.no/skoge/prost/proceedings/ifac2008/data/papers/2571.pdf), *17th IFAC World Congress* (2008), §2, “Time stamping concept,” for the ideal encoder's half-count position error. The inequality is the two-sample propagation of the source's half-count bound, not an accuracy claim for its timestamp estimator.

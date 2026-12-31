# Scope and proof dependencies

Section 1.5 of the written proof uses Corollary 1.3 of Joel A. Tropp,
*Freedman's inequality for matrix martingales*. The library proves a vector estimate
by the exponential method on finite iid products in `vector_concentration`.
For independent matrix summands on a finite iid product, `raw_concentration`
uses resampling and a trace exponential estimate to control the operator
norm of the centered sum.
These estimates replace the cited inequality in the applications.
All seven results are proved without external hypotheses.

For fixed ε in (0,1), d tending to infinity, d^ε ≤ r ≤ d^(1/ε)
and r > d² the two erasure scales differ. The target gives bounds in
this range and leaves a sharp general threshold open.

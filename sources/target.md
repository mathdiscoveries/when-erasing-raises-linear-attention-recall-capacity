# When do causal erase gates raise the perfect-recall capacity of linear attention?

## Setting

`log` is the natural logarithm. For integers r, d >= 2 put Q = rd and L = log(rd). S^{n-1} is the unit sphere of R^n and I_d the d x d identity matrix.

For an integer m >= 2 draw keys k_1,...,k_m in S^{d-1} and values v_1,...,v_m in S^{r-1}, all mutually independent and uniform on their spheres. Let F_t = sigma((k_s, v_s) : s <= t).

A **causal scalar gate schedule** of length m is a sequence of random pairs ((b_t, w_t))_{t=1}^m such that (b_t, w_t) is F_t-measurable, the erase rate b_t lies in [0,1] and the write strength w_t lies in R. It may depend on m, r, d, t and on the whole history (k_s, v_s)_{s<=t}, but not on later pairs. It is **write-only** if b_t = 0 for all t. From S_0 = 0 in R^{r x d} the memory evolves by

    S_t = S_{t-1}(I_d - b_t k_t k_t^T) + w_t v_t k_t^T,   t = 1,...,m.

**Perfect recall** is the event

    A = { v_i^T S_m k_i > v_j^T S_m k_i for all i != j in {1,...,m} }.

**Regime.** Fix epsilon in (0,1). All limits are along an arbitrary sequence of integer pairs (r,d) with d -> infinity and d^epsilon <= r <= d^{1/epsilon}. Then log(rd)/min(r,d) -> 0. Suprema and infima over m are over integers.

**Scales.** Define

    M_write(r,d) = rd / (2 log(rd) + log r),
    M_up(r,d)    = rd / (2 log(rd) + log min(r,d)),
    M_low(r,d)   = rd / (2 log(rd) + Lambda(r,d)),

where Lambda(r,d) = log r if r <= d, and Lambda(r,d) = max(log d, log(r/d)) if r > d.

These satisfy M_write <= M_low <= M_up. Moreover M_low = M_up if r <= d^2; M_write = M_low = M_up if r <= d; and M_write < M_low if r > d.

## Results

**Theorem 1 (write-only capacity, every aspect ratio).** In the regime above, for every fixed delta in (0,1) there are write-only causal schedules, one for each (m,r,d), such that

    inf_{2 <= m <= (1-delta) M_write(r,d)} P(A) -> 1,

and for every fixed delta > 0,

    sup_{m >= (1+delta) M_write(r,d)}  sup_{write-only causal schedules} P(A) -> 0.

**Theorem 2 (capacity with erase gates).** In the regime above:

(i) for every fixed delta in (0,1) there are causal schedules, one for each (m,r,d), such that inf_{2 <= m <= (1-delta) M_low(r,d)} P(A) -> 1;

(ii) for every fixed delta > 0, sup_{m >= (1+delta) M_up(r,d)} sup_{causal schedules} P(A) -> 0, the inner supremum being over all causal scalar gate schedules with b_t in [0,1] and w_t in R.

Consequently, along every sequence in the regime with r <= d^2, the leading-order perfect-recall capacity of causal scalar-gated linear attention is exactly

    rd / (2 log(rd) + log min(r,d)).

**Corollary 3 (erasing helps exactly when r outgrows d).** Let C_all(r,d) be the largest integer m_0 such that for every 2 <= m <= m_0 some causal schedule of length m has P(A) >= 1/2, and let C_write(r,d) be the same quantity for write-only causal schedules. In the regime above,

    C_write = (1+o(1)) M_write   and   (1-o(1)) M_low <= C_all <= (1+o(1)) M_up.

Hence, if r = d^{rho+o(1)} with a fixed rho in (0, infinity), the ratio C_all/C_write

- tends to 1 if rho <= 1;
- tends to (3 rho + 2)/(2 rho + 3) > 1 if 1 < rho <= 2, a function that increases to 8/7 at rho = 2;
- has all its limit points in [(3 rho + 2)/(3 rho + 1), (3 rho + 2)/(2 rho + 3)], hence above 1, if rho > 2.

So causal erase gates raise the leading-order capacity if and only if rho > 1.

**Corollary 4 (the original question).** It was asked whether M_causal(r,d) = ((log 2)/4) rd/log(rd) is the sharp capacity of causal scalar gates; in particular, whether

(b) for every fixed delta > 0, sup_{m >= (1+delta) M_causal} sup_{causal schedules} P(A) -> 0.

Statement (b) is false along every sequence in the regime: M_write(r,d) > rd/(3 log(rd)) = (4/(3 log 2)) M_causal(r,d), and 4/(3 log 2) = 1.923..., so for every fixed delta in (0, 0.92) write-only schedules already give sup_{m >= (1+delta) M_causal} P(A) -> 1.

## Not claimed

For r > d^2 the capacity with erase gates is only located in [M_low, M_up]. Nothing is claimed when log r / log d tends to 0 or to infinity. All statements are leading-order and asymptotic.

# Proof

Notation is that of `target.md`: Q = rd, L = log Q. Put n = min(r,d) and κ = ε/(1+ε). In the regime, r, d ≥ Q^κ, so n ≥ Q^κ. Norms: |·| Euclidean, ‖·‖_F Frobenius, ‖·‖ operator. ⟨·,·⟩ is the Frobenius inner product. For symmetric positive definite B, B^s is the usual power.

**Plan.** Section 1 collects tools. Section 2 treats small m. Section 3 constructs the schedules of Theorems 1 and 2(i); both come from one construction with two kinds of repair epoch. Section 4 proves both ceilings by one argument. Section 5 derives the corollaries.

**Idea.** A pair (i,j) is in danger when v_j^T S k_i is close to the signal v_i^T S k_i. The history shows which pairs are in danger, and later gates can push them back. A *write* gate w_t = g - (Q/T) v_t^T G k_t, used for T steps, changes the memory by -G on average, given the history before these steps. This holds for every T ≥ 1 (see 1.4); the length T matters for the fluctuations about the mean. An *erase* gate b_t that is a quadratic form in k_t, with a small base rate β that keeps it in [0,1], used for T steps, turns the old memory S on average into approximately (1-β/d)^T S(I-H), for a chosen small symmetric H. The factor (1-β/d)^T is a shrinkage that is present even for H = 0; in Section 3 it tends to 1.

The lengths √r and √min(r,d) are probabilistic scales. *Repair:* for m ≤ (1-δ)M_write, resp. m ≤ (1-δ)M_low, the schedules of Section 3 repair, with high probability, the dangerous pairs they find. The write-only schedules do this in epochs of length at least √r·Q^{δ/6}; the schedules with erase gates, if d < r ≤ d², in epochs of length at least √d·Q^{δ/6}, erasing in those shorter than r/√d. With high probability the last epoch creates no new danger for the main items. *Obstruction:* for m above M_write (write-only schedules, ν = r) or M_up (all causal schedules, ν = min(r,d)) by a factor 1+δ, δ ≤ 1, and for any fixed schedule, Section 4 shows that with high probability one of the last ⌊ν^{1/2-δ/16}⌋ items makes a mistake with an old item that these last gates cannot repair without a failure of recall elsewhere. This yields the terms log r and log min(r,d). For r > d² the repair length of Section 3 is √(r/d)·Q^{δ/6} instead, and the two bounds for erase gates differ. None of this says that each single late mistake is irreversible. For example, let r = d = 2, m = 3, b_t = 0, with keys e_1, (e_1+√3e_2)/2, (e_1-√3e_2)/2, values e_1, e_2, (e_1-e_2)/√2 and writes 1, 2.2, 0.5. After two steps the first item loses to the second by 0.1, and after the third step all items are recalled.

**Conventions.** ε and δ are fixed. C denotes constants depending only on (ε,δ), possibly different at each occurrence. f ≲ g means |f| ≤ C L^C g, where g ≥ 0 and f may have either sign; if f is a vector or a matrix, |f| is its Euclidean or Frobenius norm. ϖ denotes any quantity with 0 ≤ ϖ ≤ C Q^{-1/C}; so L^C ϖ, √ϖ and finite sums of ϖ's are again ϖ. O(ϖ) denotes a quantity of either sign whose absolute value is at most ϖ. An event holds *wvhp* if for every A its probability is at least 1 - C_A Q^{-A}, and *whp* if its probability tends to 1; both are uniform in m and in the schedule. Intersections of at most Q^C events that hold wvhp hold wvhp. All statements are for Q large. When we work conditionally on a history, "wvhp" refers to the conditional probability, with constants uniform over the histories allowed.

---

## 1. Tools

Let x be uniform on S^{q-1}, and u a fixed unit vector.

**1.1 (linear forms).** E(u·x)^{2p} = (2p-1)!!/(q(q+2)…(q+2p-2)) ≤ (2p-1)!!/q^p, so E e^{λ u·x} ≤ e^{λ²/(2q)}, and P(u·x ≥ s) ≤ e^{-qs²/2} for s ≥ 0. In particular |u·x| ≤ L/√q wvhp.

**1.2 (quadratic forms, upper tail).** Let B ⪰ 0 with tr B = 1 and 0 ≤ θ < 1/2. Then E e^{θ q x^TBx} ≤ (1-2θ)^{-1/2}. Indeed x^TBx is a convex combination of terms (u_l·x)², so by convexity of exp it is enough to take B = uu^T. For that B, let g ~ N(0,I_q), g = Rx with R independent of x and E R² = q; Jensen in R gives E e^{θ(u·g)²} ≥ E e^{θq(u·x)²}. Hence for every B ⪰ 0 and s ≥ 0, P(q x^TBx > s tr B) ≤ √2 e^{-s/4} (for B = 0 the event is empty). Also, with Z = q(u·x)², E Z = 1 and E Z² ≤ 3, so E e^{-θZ} ≤ 1-θ+3θ²/2 ≤ e^{-θ+3θ²/2} for θ ≥ 0.

**1.3 (quadratic forms, two sides).** Let q ≥ Q^κ and B symmetric q×q. Then wvhp |x^TBx - tr B/q| ≤ L³‖B‖_F/q. *Proof.* Subtracting (tr B/q)I does not increase ‖B‖_F, so let tr B = 0, B ≠ 0. For g ~ N(0,I_q) and |θ|‖B‖ ≤ 1/4, the inequality -½log(1-2y) ≤ y+2y² (|y| ≤ 1/4) gives E e^{θ g^TBg} ≤ e^{2θ²‖B‖_F²}. With θ = ±1/(4‖B‖_F), P(|g^TBg| ≥ L³‖B‖_F/2) ≤ 2e^{1/8-L³/8}. And |g|² ≥ q/2 except with probability e^{-cq}. Now x = g/|g|. ∎ For a fixed matrix B with q columns, applying this to B^TB gives |Bx| ≲ ‖B‖_F/√q wvhp. For v uniform on S^{r-1}, k uniform on S^{d-1}, independent, and a fixed r×d matrix G, it follows by 1.1 that |v^TGk| ≤ L^6‖G‖_F/√Q wvhp.

**1.4 (means).** For fixed G ∈ R^{r×d}, E[(v^TGk) v k^T] = G/Q. For K symmetric d×d, the fourth moments E[k_ak_bk_ck_e] = (1_{ab}1_{ce}+1_{ac}1_{be}+1_{ae}1_{bc})/(d(d+2)) give E[(k^TKk) kk^T] = (tr(K) I+2K)/(d(d+2)), hence

    E[ ( (d(d+2)/2) k^TKk - (d/2) tr K ) kk^T ] = K.

**1.5 (martingales).** *Matrix Freedman inequality* (J. Tropp, Freedman's inequality for matrix martingales, 2011, Cor. 1.3): if (X_t) are p×q matrix martingale differences with ‖X_t‖ ≤ b, then for x ≥ 0 the probability that ‖Σ_tX_t‖ ≥ x while ‖Σ_tE_{t-1}X_tX_t^T‖ ≤ σ² and ‖Σ_tE_{t-1}X_t^TX_t‖ ≤ σ² is at most (p+q)exp(-x²/(2σ²+2bx/3)). Here b ≥ 0 and σ ≥ 0. For x = 0 the bound is read as p+q; it is trivial, since p+q ≥ 1. For x > 0 and b = σ = 0 it is read as 0; this is right, since then every X_t vanishes.

*Consequence.* Let Y_t (t ≤ T ≤ Q^C) be adapted random p×q matrices, p,q ≤ Q^C, ‖Y_t‖_F ≤ Q^C, and let b ≥ 0 and σ ≥ 0 be numbers fixed at time 0 such that wvhp ‖Y_t‖ ≤ b for all t, and ‖ΣE_{t-1}Y_tY_t^T‖, ‖ΣE_{t-1}Y_t^TY_t‖ ≤ σ². Then for every A, wvhp

    ‖Σ_t(Y_t - E_{t-1}Y_t)‖ ≤ L³(σ+b) + Q^{-A}.

*Proof.* Replace Y_t by Y_t1{‖Y_t‖ ≤ b}. Wvhp this changes no Y_t; it changes Σ E_{t-1}Y_t by at most ΣQ^CP_{t-1}(‖Y_t‖ > b), whose expectation is ≤ C_AQ^{-A} for every A, so by Markov it is ≤ Q^{-A} wvhp. The centred truncated terms are bounded by 2b, and their predictable quadratic variations are at most σ². If b = 0 (in particular if b = σ = 0), every truncated term is 0, so the centred truncated sum is 0 and only the error Q^{-A} remains. Let b > 0. Then x = L³(σ+b) > 0 and the denominators below are positive, also when σ = 0. Stop when the variation bound fails and use Freedman with this x: the exponent is at least L^6(σ+b)²/(2σ²+(4/3)L³b(σ+b)) ≥ L³/4. ∎

For vectors, or matrices regarded as vectors with the Frobenius norm, the variation condition is implied by ΣE_{t-1}|Y_t|² ≤ σ². We refer to all of this as **1.5**. In applications |Y_t|² may exceed its typical size on events of probability ≤ C_AQ^{-A}; as ‖Y_t‖_F ≤ Q^C these contribute ≤ Q^{-A} to second moments, and we do not mention them again.

**1.6 (lower tail).** If q → ∞, s → 0, s√q → ∞, then P(u·x ≥ s) ≥ exp(-(1+o(1))qs²/2). *Proof.* The density of u·x is c_q(1-z²)^{(q-3)/2} with c_q ≥ ((q-2)/7)^{1/2} (log-convexity of the Gamma function). Integrate over [s, s+q^{-1/2}] and use log(1-y) ≥ -y-y² on [0,1/2]. ∎

Items 1.1, 1.6 and 4.1(i) below also occur in the finding "Erasure Schedules Cannot Raise the Leading Perfect-Recall Ceiling of Linear Attention" (not published). They are proved again here in full, and nothing rests on it.

---

## 2. Small m

Let 2 ≤ m ≤ Q/(10L), b_t = 0, w_t = 1, so S_m = Σ_sv_sk_s^T. Fix i ≠ j. Then

    v_i^TS_mk_i - v_j^TS_mk_i = 1 - v_i·v_j + ((v_i-v_j)·v_j)(k_j·k_i) + Σ_{s≠i,j}((v_i-v_j)·v_s)(k_s·k_i).

Wvhp |v_i·v_j|, |k_i·k_j| = ϖ (1.1). Given (k_i,v_i,k_j,v_j) with this property, the sum X has independent terms. With y = v_i-v_j, |y|² ≤ 2+ϖ and λ = 5L, 1.1 and 1.2 give E e^{-λ(y·v_s)(k_s·k_i)} ≤ E e^{λ²|y|²(k_s·k_i)²/(2r)} ≤ (1-λ²|y|²/Q)^{-1/2} ≤ exp((1+ϖ)λ²/Q). So P(X ≤ -(1-ϖ)) ≤ exp(-(1-ϖ)5L + (1+ϖ)25L²m/Q) ≤ Q^{-2.5+ϖ}. Summing over at most Q² pairs, P(A) → 1 uniformly in this range. From now on, in Section 3, m > Q/(10L).

---

## 3. The schedules

### 3.1 Two modes, parameters

*Mode W* is used for Theorem 1 (all r,d) and for Theorem 2(i) when r ≤ d. *Mode E* is used for Theorem 2(i) when r > d. Put

    μ² = r  (mode W),      μ² = max(d, r/d)  (mode E, r > d).

Then log μ² = log r, resp. = Λ(r,d). So in both cases we must treat

    (3.1)   Q/(10L) < m ≤ (1-δ) Q/(2L + 2 log μ),

and we may assume δ ≤ 1/2. Note Q^{κ/2} ≤ μ ≤ Q^{1/2}, m/Q ≤ 1/(2L), and m/d ≥ r/(10L), m/r ≥ d/(10L), m/n ≥ max(r,d)/(10L).

Constants: δ_1 = δ/100, τ_0 = 1-10δ_1, D = ⌈20/δ⌉, c = min(δ_1²/2, κ/10), ς = c/100, B = ⌈Q^{c/16}⌉, E = ⌈24/δ⌉+1, and p_* = (Qμ)^{-1-δ/2} ≤ Q^{-1-δ/2}μ^{-1}.

**(3.2) Tails.** Let v be uniform on S^{r-1} and s ∈ R^r fixed.

- If |s|² ≤ (1+δ_1)m/d, then P(v·s ≥ τ_0-δ_1) ≤ p_* and P(v·s ≤ -δ_1) ≤ Q^{-c}.
- If l ≤ D is a positive integer and |s|² ≤ l(1+2δ_1)m/d, then P(v·s ≥ l(τ_0-δ_1)) ≤ p_*^l.
- If |s|² ≤ (1+δ_1)m/d, then P(|v·s| ≥ 1.5) ≤ 2Q^{-2.2}. The same holds for k uniform on S^{d-1} and |s|² ≤ (1+δ_1)m/r.

*Proof.* By 1.1 and (3.1), the exponent in the second item is at least l(1-11δ_1)²Q/(2(1+2δ_1)m) ≥ l(1-24δ_1)(1+δ)(L+log μ) ≥ l(1+δ/2)(L+log μ); the first bound of the first item is the same with l = 1. For the second bound, δ_1²Q/(2(1+δ_1)m) ≥ δ_1²L/(1+δ_1) ≥ cL. For the third, 2.25Q/(2(1+δ_1)m) ≥ 2.2L. ∎

**Time structure.** T_1 = ⌈mQ^{-c/8}⌉, T_E = ⌈μQ^{δ/6}⌉ and T_e = ⌈T_1^{1-(e-1)/(E-1)}T_E^{(e-1)/(E-1)}⌉. As Q^{1/3} ≤ T_1/T_E ≤ Q, T_e is non-increasing in e and

    (3.3)   T_{e-1} ≤ 2Q^{δ/24}T_e (e ≥ 2),    T_e ≥ μQ^{δ/6},    T_e = ϖm.

Let n_0 = m-ΣT_e = (1-ϖ)m, n_e = n_{e-1}+T_e, J_e = (n_{e-1},n_e]; so n_E = m. Items i ≤ n_0 are *main*, the others *new*. Write S^e = S_{n_e}.

**Kinds of epochs.** In mode W every epoch is a *write epoch*. In mode E, epoch e is a write epoch if T_e ≥ r/μ and an *erase epoch* if T_e < r/μ. Epoch 1 is always a write epoch, because r/μ ≤ r/√d ≤ T_1. In mode W, T_e ≥ μ = r/μ. So in both modes

    (3.4)   T_e ≥ r/μ in every write epoch;   in erase epochs r > d, μ² ≥ d, μ² ≥ r/d, T_e < r/μ ≤ r/√d.

### 3.2 The schedule and the sizes

**Main phase (t ≤ n_0):** b_t = 0, w_t = 1. So S^0 = Σ_{s≤n_0}v_sk_s^T.

**Danger lists.** Split [n_0] into B intervals ("blocks") of length ≤ n_0/B+1, and let a(i) be the block of i. For a set 𝒜 of blocks let Ŝ_𝒜 be the sum of v_sk_s^T over main s whose block is not in 𝒜. For blocks a,b and j ∈ b put

    Π_j^{ab} = { i ∈ a, i ≠ j : |Ŝ_{{a,b}}k_i|² ≤ (1+δ_1)m/d,  v_j^TŜ_{{a,b}}k_i ≥ τ_0 },
    Π_j^{a,own} (for j ∈ a) = {j} if |Ŝ_{{a}}k_j|² ≤ (1+δ_1)m/d and v_j^TŜ_{{a}}k_j ≤ -δ_1, and ∅ otherwise.

For e ≥ 2 and j ∈ J_{e-1} put

    Π_j = { i ≤ n_0 : |S^{e-2}k_i|² ≤ (1+δ_1)m/d,  v_j^TS^{e-2}k_i ≥ τ_0 }.

Any list with more than D elements is replaced by ∅.

**Epoch 1 (write).** Let 𝒢_b be the σ-field of all main keys and all main values outside block b. Put h_j^{ab} = Σ_{i∈Π_j^{ab}}k_i, similarly h_j^{a,own}, and

    G^{ab} = Σ_{j∈b}( v_jh_j^{abT} - E[v_jh_j^{abT}|𝒢_b] ),   G^{a,own} = Σ_{j∈a}( v_jh_j^{a,own,T} - E[ · |𝒢_a] ),
    G_1 = 2Σ_{a,b}G^{ab} - 2Σ_aG^{a,own},     Γ_1² = Q^{1-c/2}.

**Write epoch e ≥ 2.** With h_j = Σ_{i∈Π_j}k_i,

    G_e = 2Σ_{j∈J_{e-1}}( v_jh_j^T - E[v_jh_j^T|F_{n_{e-2}}] ),   Γ_e² = Q^ς(1+N_e),   N_e = T_{e-1}Q^{-δ/2}/μ.

In a write epoch, if ‖G_e‖_F > Γ_e replace G_e by 0. Then for t ∈ J_e

    b_t = 0,   w_t = 4+L^6A_e-(Q/T_e)v_t^TG_ek_t,   A_e = √QΓ_e/T_e.

**Erase epoch e** (so e ≥ 2). Let u_l = S^{(e-1)T}v_l, û_j = 2u_j/|u_j|² (0 if u_j = 0), 𝓑_e = {(i,j) : j ∈ J_{e-1}, i ∈ Π_j},

    H = Σ_{(i,j)∈𝓑_e}(û_jk_i^T+k_iû_j^T),   η_e² = Q^ς(1+N_e)/d,

with H replaced by 0 if ‖H‖_F > η_e. Put β = β_e = L^6dη_e/T_e, and

    𝖠 = (1-β/d)(I-H)^{1/T_e},   K = I-𝖠,   b_t° = (d(d+2)/2)k_t^TKk_t-(d/2)tr K.

For t ∈ J_e set w_t = 4, and b_t = b_t° if b_t° ∈ [0,1], b_t = 0 otherwise.

All this is computable from the history at the time it is used, so the schedule is causal. In mode W it is write-only.

**(3.5) Sizes.** *Write epochs.* A_1² ≤ Q·Q^{1-c/2}/(m²Q^{-c/4}) = ϖ. For e ≥ 2, multiplying the two lower bounds T_e ≥ r/μ and T_e ≥ μQ^{δ/6} gives T_e² ≥ rQ^{δ/6}, so by (3.3)

    A_e² = Q^{1+ς}/T_e² + Q^{1+ς}N_e/T_e² ≤ dQ^{ς-δ/6} + 2Q^{1+ς-11δ/24}/(μT_e) ≤ dQ^{ς-δ/6}+2dQ^{ς-11δ/24} = ϖd,
    T_eA_e² ≤ Q^{1+ς}/T_e+2Q^{1+ς-11δ/24}/μ = ϖQ.

(Here ς ≤ δ_1²/200 is much smaller than δ/6.) Put R_e = 4+2L^6A_e. Hence in all write epochs

    R_e² = ϖd,   T_eR_e² = ϖm,   Γ_e² = ϖm,   and, if e ≥ 2,   N_e ≤ ϖm.

The number N_e is defined for e ≥ 2 only, and epoch 1 does not use it: there A_1² = ϖ gives R_1 ≤ 5 for large Q, so R_1² = ϖd and T_1R_1² ≤ 25T_1 = ϖm, and Γ_1² = Q^{1-c/2} = ϖm because m > Q/(10L). For e ≥ 2, N_e ≤ T_{e-1}Q^{-δ/2} ≤ ϖm.

By 1.3, given ‖G_e‖_F ≤ Γ_e, wvhp 4 ≤ w_t ≤ R_e for all t ∈ J_e.

*Erase epochs.* By (3.3), (3.4), N_e ≤ 2Q^{-11δ/24}T_e/μ ≤ 2Q^{-11δ/24}r/μ² ≤ 2dQ^{-11δ/24}. Hence N_e = ϖd and η_e² = ϖ (note ς < κ). Next

    (dη_e/T_e)² = dQ^ς(1+N_e)/T_e² ≤ Q^{ς-δ/3}d/μ²+2Q^{ς-11δ/24}d/(μT_e) = ϖ,

so β = ϖ. Moreover βT_e/d = L^6η_e = ϖ and β²T_e/d = L^{12}Q^ς(1+N_e)/T_e = ϖ. Finally T_e/r ≤ 1/μ = ϖ, and T_e ≤ r.

We write w_i = 1 for main i. In all cases w_i² = ϖd or w_i ≤ 4, so w_i² = ϖd for all i.

### 3.3 The repair matrices of write epochs

**Lemma 3.1.** Let 𝒢 be a σ-field, J a finite index set with |J| ≤ Q, and v_j (j ∈ J) random vectors whose joint conditional law given 𝒢 is the product of the uniform laws on S^{r-1}; that is, given 𝒢 they are independent and each of them is uniform. Let k_i (i ∈ I ⊂ [m]) be 𝒢-measurable unit vectors with |k_i·k_{i'}| ≤ L/√d for i ≠ i' and ‖Σ_Ik_ik_i^T‖ ≲ m/d. Let Π_j ⊂ I be determined by 𝒢 and v_j, |Π_j| ≤ D, q_ij = P(i∈Π_j|𝒢), and suppose Σ_{ij}q_ij ≤ N and Σ_iq_ij ≤ q̄ (all j), Σ_jq_ij ≤ q̄ (all i), where 0 ≤ N ≤ Q and 0 ≤ q̄ ≤ 1 are constants; the lower bounds are part of the hypothesis, because the conditions on the sums do not imply q̄ ≥ 0 when I and J are empty. Put h_j = Σ_{Π_j}k_i, G = Σ_J(v_jh_j^T-E[v_jh_j^T|𝒢]). Let z be a 𝒢-measurable unit vector that is some k_{i(z)}, i(z) ∈ I, or satisfies |z·k_i| ≤ L/√d for all i ∈ I. Let χ_j(z) = 1 if z = k_{i(z)} and i(z) ∈ Π_j, and 0 otherwise. Let y be a 𝒢-measurable unit vector or y = v_l with l ∈ J. Then wvhp:

1. |y^TGz-Σ_j(y·v_j)χ_j(z)| ≲ √(N/Q)+n^{-1/2}+q̄;
2. |Gz| ≲ Σ_jχ_j(z)+√(N/d)+1;
3. |G^Ty| ≲ √(N/r)+1;
4. ‖G‖_F ≲ √N+1 and ‖G‖² ≲ 1+N/r+q̄m/d.

*Proof.* Write h_j·z = χ_j(z)+h'_j, where |h'_j| ≤ DL/√d and h'_j = 0 if Π_j = ∅; P(Π_j≠∅|𝒢) ≤ Σ_iq_ij. If y = v_l, condition also on v_l; the other v_j are still independent uniform.

(1) The variables (y·v_j)h'_j, j ≠ l, are ≲ Q^{-1/2} wvhp and the sum of their second moments is ≲ N/Q; use 1.5. The means of (y·v_j)χ_j(z) add up to at most q̄ in absolute value. For y = v_l, the term j = l is h_l·z = χ_l(z)+O(DL/√d), minus v_l^TE[v_lh_l^T|𝒢]z, which is at most Dq̄ in absolute value. (2) The same with the vectors v_jh'_j, of norm ≲ 1 and with second moments adding up to ≲ N/d. (3) The vectors (y·v_j)h_j, j ≠ l, are ≲ r^{-1/2} with second moments adding up to ≲ N/r; the term j = l is at most 2D. (4) |v_jh_j^T|_F ≤ D, ΣE‖v_jh_j^T‖_F² ≤ D²N. For the operator norm use 1.5 with b = D. For a unit x, E[(x·v_j)²|h_j|²] ≲ P(Π_j≠∅)/r up to Q^{-A}, so ‖ΣE v_jh_j^Th_jv_j^T‖ ≲ N/r+Q^{-A}. By Cauchy–Schwarz h_jh_j^T ⪯ DΣ_{i∈Π_j}k_ik_i^T, so ‖ΣE h_jh_j^T‖ ≤ D‖Σ_i(Σ_jq_ij)k_ik_i^T‖ ≲ q̄m/d. ∎

### 3.4 The main phase

By 1.1 and 1.5 the following event Ω_0 holds wvhp: |v_i·v_j| ≤ L/√r and |k_i·k_j| ≤ L/√d for all i ≠ j ≤ m, and ‖Σ_{i≤n_0}k_ik_i^T‖ ≲ m/d. (For the last item, the mean is (n_0/d)I, b = 1, σ² = n_0/d.)

**Lemma 3.2.** Whp, indeed wvhp, for all sets 𝒜 of at most D+1 blocks, with Ŝ = Ŝ_𝒜, and all main i ≠ i', j:

- (H1) ‖Ŝ‖_F² = (1+O(ϖ))m and ‖Ŝ‖² ≲ m/n;
- (H2) if the blocks of i, i' are in 𝒜: |Ŝk_i|² = (1+O(ϖ))m/d, |Ŝ^Tv_i|² = (1+O(ϖ))m/r, |⟨Ŝk_i,Ŝk_{i'}⟩| ≤ ϖm/d;
- (H3) if a(i) ∈ 𝒜: |(S^0-Ŝ)k_i| ≤ ϖ√(m/d), |(S^0-Ŝ)^Tv_i| ≤ ϖ√(m/r); if a(i),a(j) ∈ 𝒜: v_j^T(S^0-Ŝ)k_i = 1{i=j}+O(ϖ).

*Proof.* There are at most (B+1)^{D+1} ≤ Q^C sets 𝒜, so fix 𝒜 and the items. (H1): Let X_t be the partial sums of Ŝ. ‖X_t‖_F² = ‖X_{t-1}‖_F²+2v_t^TX_{t-1}k_t+1. While ‖X_{t-1}‖_F² ≤ 2m, the martingale increments are ≲ √(m/Q) ≤ 1 with conditional variance ≤ 8m/Q ≤ 8. So by 1.5 for the stopped martingale, ‖Ŝ‖_F² is within O(L³√m) of the number of terms, which is (1-O(ϖ))m, and no stopping occurs. For the operator norm, 1.5 with b = 1 and σ² = m/n. (H2): k_i is independent of Ŝ. By 1.3 with Ŝ^TŜ, |Ŝk_i|² differs from ‖Ŝ‖_F²/d by ≲ ‖Ŝ‖‖Ŝ‖_F/d ≲ m/(d√n) = ϖm/d; similarly for v_i. Given Ŝ and k_i, 1.1 gives |k_{i'}·Ŝ^TŜk_i| ≲ d^{-1/2}‖Ŝ‖|Ŝk_i| ≲ (m/d)n^{-1/2}. (H3): S^0-Ŝ is the sum over at most (D+1)(m/B+1) items s. For the first claim, the term s = i has norm 1 = ϖ√(m/d); the others are independent given k_i with norms ≲ d^{-1/2} and second moments adding up to ≲ m/(Bd). Use 1.5. The second is the same. For the third, the terms s = i, s = j give 1 if i = j and are ≲ n^{-1/2} otherwise; the others are ≲ Q^{-1/2} with second moments adding up to ≲ m/(BQ) = ϖ. ∎

Put D̂_ij = v_j^TŜ_{{a(i),a(j)}}k_i for main i,j. By (H3),

    (3.6)   v_j^TS^0k_i = 1{i=j}+D̂_ij+O(ϖ).

By (H2), (3.2) and a union bound over ≤ Q² pairs, whp |D̂_ij| ≤ 1.5 for all main i,j. (Precisely: v_j is independent of s = Ŝk_i, and the probability that |s|² ≤ (1+δ_1)m/d and |v_j·s| ≥ 1.5 is at most 2Q^{-2.2}. This is how (3.2) is always used: the norm condition is part of the event estimated, and its failure is accounted for once.)

**Short lists.** *Whp, for each main i at most D indices j ≠ i have D̂_ij ≥ τ_0, and for each main j at most D indices i ≠ j have D̂_ij ≥ τ_0.* Suppose i and distinct j_1,…,j_D ≠ i violate the first claim (D of them suffice). Let 𝒜 consist of the blocks of all these items. By (H3), for 𝒜 and for {a(i),a(j_q)}, v_{j_q}^TŜ_𝒜k_i ≥ τ_0-δ_1 for all q. Given Ŝ_𝒜 and k_i the v_{j_q} are independent, so by (3.2) the probability (with the norm condition) is ≤ p_*^D. The number of choices is ≤ Q^{1+D}, and Q^{1+D}p_*^D ≤ Q^{1-δD/2} ≤ Q^{-9}. For j and i_1,…,i_D, put s = Σ_qŜ_𝒜k_{i_q}; then v_j·s ≥ D(τ_0-δ_1), and by (H2) |s|² ≤ D(1+δ_1)m/d+D²ϖm/d ≤ D(1+2δ_1)m/d. As v_j is independent of s, (3.2) gives p_*^D again. ∎

So whp no list Π_j^{ab} is emptied for length, and no norm condition in the lists fails.

**Lemma 3.3 (G_1).** Whp G_1 is not replaced by 0, ‖G_1‖² ≲ m/n, and for all main i, j

    v_j^TG_1k_i = ρ^1_ij+O(ϖ),  where ρ^1_ij = 2·1{i≠j, D̂_ij ≥ τ_0} - 2·1{i=j, D̂_ii ≤ -δ_1},
    |G_1k_i| ≤ ϖ√(m/d),   |G_1^Tv_j| ≤ ϖ√(m/r).

*Proof.* Apply Lemma 3.1 to each G^{ab} with 𝒢 = 𝒢_b, J = b, I = a. The field 𝒢_b is generated by keys and by values outside b, so given 𝒢_b the values v_j (j ∈ b) are independent and uniform, as the lemma requires. Here Ŝ_{{a,b}} is 𝒢_b-measurable, and by (3.2) and the norm condition in the list, q_ij ≤ p_* always. So q̄ = mp_* ≤ Q^{-δ/2} ≤ Q^{-c} and N = m²p_* ≤ Q^{1-δ/2} ≤ Q^{1-c}. For G^{a,own} take 𝒢_a, J = I = a; q_ij ≤ Q^{-c}1{i=j}, q̄ = Q^{-c}, N = Q^{1-c}. The hypotheses on the keys concern main keys only. Let Ω_key be the event that |k_i·k_{i'}| ≤ L/√d for all main i ≠ i' and ‖Σ_{i≤n_0}k_ik_i^T‖ ≲ m/d, with the constant of Ω_0. It is determined by the main keys, so it belongs to every 𝒢_b, and it contains Ω_0, so it holds wvhp. We condition on 𝒢_b only on Ω_key, and on no other part of Ω_0: the bounds in Ω_0 on the values in b and on the new items are not 𝒢_b-measurable. On Ω_key the conclusions of the lemma fail with conditional probability ≤ C_AQ^{-A} for each matrix and each pair of test vectors, so without conditioning they fail with probability ≤ P(Ω_key^c)+C_AQ^{-A}. There are at most Q^C such choices. By a union bound, whp all these conclusions, Ω_0, the events of Lemma 3.2 and the short lists hold together, and from here on we argue on this intersection. Test vectors: all main keys and all main values; a main value is 𝒢_b-measurable or is v_l with l ∈ b. There are at most 2B² ≤ 8Q^{c/8} matrices. The errors in item 1 add up to ≲ Q^{c/8}(Q^{-c/2}+Q^{-κ/2}+Q^{-c}) = ϖ, as c ≤ κ/10. By the short lists, for fixed z = k_i the numbers χ_j(z), summed over j and over all the matrices, add up to at most D+1. In item 1 a term with j ≠ l has |v_l·v_j| ≤ L/√r, so these contribute O(ϖ). What remains is the term j = l, which gives ρ^1. Item 2: |G_1k_i| ≲ 1+Q^{c/8}(Q^{(1-c)/2}d^{-1/2}+1) ≲ Q^{c/8-c/2}√r+Q^{c/8} = ϖ√r, and √(m/d) ≥ (r/(10L))^{1/2}. Item 3 likewise. Item 4: ‖G_1‖_F² ≲ Q^{c/4}Q^{1-c} ≤ Γ_1² for large Q, and ‖G_1‖² ≲ Q^{c/4}(1+Q^{1-c}/r+Q^{-c}m/d) ≲ m/n. ∎

### 3.5 The induction statement

**𝓘(e)**, for 0 ≤ e ≤ E, is the conjunction of:

- (a) ‖S^e‖_F² = (1+O(ϖ))m and ‖S^e‖² ≲ m/n;
- (b) for main i ≠ i': |S^ek_i|² ≤ (1+ϖ)m/d and |⟨S^ek_i,S^ek_{i'}⟩| ≤ ϖm/d;
- (c) for new i ≤ n_e: |S^ek_i-w_iv_i|² ≤ (1+ϖ)m/d; for all j ≤ n_e: |S^{eT}v_j|² ≤ (1+ϖ)m/r;
- (d) for i ≠ j, i,j ≤ n_e: |v_j^TS^ek_i| ≤ C(1+w_iL/√r); and |v_i^TS^ek_i| ≤ C(1+w_i);
- (e) if e ≥ 1, for all i,j ≤ n_e:

      v_j^TS^ek_i = v_j^TS^{e-1}k_i - ρ^e_ij + w_i(v_i·v_j)1{i∈J_e} + O(ϖ)(1+w_i1{i=j}).

Here ρ^1 is as in Lemma 3.3 for main i, j and 0 otherwise; for e ≥ 2, ρ^e_ij = 2 if j ∈ J_{e-1} and i ∈ Π_j, and 0 otherwise.

**Proposition 3.4.** Whp 𝓘(0),…,𝓘(E) all hold.

𝓘(0) follows from Lemma 3.2 with 𝒜 = ∅, {a(i)}, {a(i),a(i')}, and from (3.6). Since E is a constant, it is enough to show: if 𝓘(e') holds whp for e' < e, then 𝓘(e) holds whp. First some facts common to both kinds of epoch.

**(3.7) Fresh readouts.** *Whp, for all i,j ≤ n_e with i ∈ J_e or j ∈ J_e: |v_j^TS^{e-1}k_i| ≤ 1.5 if i is main or i ∈ J_e, and ≤ 1.5+w_iL/√r if i is new, i ≤ n_{e-1}.* If j ∈ J_e, then v_j is independent of S^{e-1}k_i. For main i use (b) and (3.2). For i ∈ J_e, k_i is independent of S^{e-1}, and as in (H2), by (a), |S^{e-1}k_i|² = (1+O(ϖ))m/d wvhp; use (3.2) (this includes i = j). For new i ≤ n_{e-1} use (c), (3.2) and |v_j·v_i| ≤ L/√r. If i ∈ J_e and j ≤ n_{e-1}, k_i is independent of S^{(e-1)T}v_j; use (c) and (3.2). Each pair fails with probability ≤ 2Q^{-2.2}, and there are at most Q² pairs. ∎

In particular, given (e) for e, (d) for e follows from (d) for e-1 and (3.7).

**(3.8) Lists for e ≥ 2.** Condition on F_{n_{e-2}} (with 𝓘(e-2)). For j ∈ J_{e-1}, v_j is uniform and independent of S^{e-2} and the main keys, so P(i∈Π_j|F_{n_{e-2}}) ≤ p_*. *Whp no Π_j is emptied for length, and each main i lies in at most D of the lists Π_j, j ∈ J_{e-1}.* This is proved as for the short lists above, now with S^{e-2} in place of Ŝ_𝒜 and (b) in place of (H2). Also E Σ_j|Π_j| ≤ T_{e-1}mp_* ≤ N_e.

### 3.6 Write epochs

Let e be a write epoch.

**Properties of G_e.** *Whp G_e is not replaced by 0, ‖G_e‖² ≲ m/n and, for all i,j ≤ n_{e-1},*

    (3.9)   v_j^TG_ek_i = ρ^e_ij+O(ϖ),   |G_ek_i| ≤ ϖ√(m/d),   |G_e^Tv_j| ≤ ϖ√(m/r).

For e = 1 this is Lemma 3.3. For e ≥ 2 apply Lemma 3.1 with 𝒢 generated by F_{n_{e-2}} and the keys of J_{e-1}, J = J_{e-1}, I = [n_0], N = N_e, q̄ = Q^{-δ/2} (as mp_*, T_{e-1}p_* ≤ Q^{-δ/2}). Given this 𝒢 the values v_j (j ∈ J_{e-1}) are independent and uniform, and the hypotheses on the keys involve only keys k_i with i ≤ n_{e-1}, which are 𝒢-measurable. The centring in G_e agrees with E[·|𝒢], since Π_j depends only on v_j and F_{n_{e-2}}. By (3.5), √(N_e/Q) = ϖ, N_e/d = ϖm/d and N_e/r = ϖm/r. By (3.8), Σ_jχ_j(k_i) ≤ D, and terms with j ≠ l carry a factor |v_l·v_j| ≤ L/√r. So items 1–3 give (3.9). Item 4 gives ‖G_e‖_F² ≲ 1+N_e, hence ≤ Γ_e² for large Q, and ‖G_e‖² ≲ 1+N_e/r+m/d ≲ m/n. ∎

**Dynamics.** Condition on F_{n_{e-1}} with 𝓘(e-1), (3.9) and ‖G_e‖_F ≤ Γ_e. The matrices Y_t = w_tv_tk_t^T, t ∈ J_e, are independent, and by 1.4 E Y_t = -G_e/T_e exactly. Wvhp 4 ≤ w_t ≤ R_e. We use 1.5, conditioning also on (k_i,v_i), (k_j,v_j) and omitting t = i, j when i or j is in J_e. Omitting at most two steps changes the mean of a sum by the relative amount 2/T_e = ϖ. Write T = T_e, R = R_e, G = G_e.

- ‖S^e-S^{e-1}+G‖_F ≲ R√T+R, so ≤ ϖ√m. Also ‖E Y_tY_t^T‖ ≲ R²/r, ‖E Y_t^TY_t‖ ≲ R²/d, so ‖S^e-S^{e-1}+G‖² ≲ R²+TR²/n ≲ m/n, as R² ≤ d ≲ m/n and TR² ≤ m. With ‖G‖_F² ≤ Γ_e² = ϖm and ‖G‖² ≲ m/n this gives (a).
- For i ≤ n_e: |Σ_{t≠i}w_tv_t(k_t·k_i)+(1-O(ϖ))Gk_i| ≲ (R√T+R)/√d ≤ ϖ√(m/d). If i ≤ n_{e-1}, |Gk_i| ≤ ϖ√(m/d) by (3.9). If i ∈ J_e, |Gk_i| ≲ Γ_e/√d = ϖ√(m/d) by 1.3, and |S^{e-1}k_i|² = (1+O(ϖ))m/d. Hence (b), and (c) for columns.
- For j ≤ n_e: |Σ_{t≠j}w_tk_t(v_t·v_j)+(1-O(ϖ))G^Tv_j| ≲ (R√T+R)/√r ≤ ϖ√(m/r). Moreover |G^Tv_j| ≤ ϖ√(m/r), by (3.9) or, for j ∈ J_e, by 1.3. For j ∈ J_e there is one more term w_jk_j, of norm ≤ R = ϖ√d ≤ ϖ√(m/r), and |S^{(e-1)T}v_j|² = (1+O(ϖ))m/r. Hence (c) for rows.
- For i,j ≤ n_e: Σ_{t≠i,j}w_t(v_j·v_t)(k_t·k_i) = -(1-O(ϖ))v_j^TGk_i+O(ϖ), as the terms are ≲ R/√Q with second moments adding up to ≲ TR²/Q = ϖ. If i,j ≤ n_{e-1} use (3.9). Otherwise |v_j^TGk_i| ≤ ϖ, where v_j^TGk_i itself may have either sign: if j ∈ J_e, i ≤ n_{e-1}, then |v_j^TGk_i| ≲ |Gk_i|/√r ≤ ϖ√(m/Q); similarly if i ∈ J_e, j ≤ n_{e-1}; if both are in J_e, then |v_j^TGk_i| ≲ Γ_e/√Q = ϖ by 1.3 (also for i = j). The term t = j ≠ i is w_j(k_j·k_i), again of either sign, and |w_j(k_j·k_i)| ≲ R/√d = ϖ. So both quantities enter the readout as O(ϖ). The term t = i is w_i(v_i·v_j). This is (e).

So 𝓘(e) holds.

### 3.7 Erase epochs

Let e be an erase epoch. So r > d, n = d, e ≥ 2, and by (3.5) T := T_e ≤ r, N_e = ϖd, η := η_e = ϖ, β = ϖ, βT/d = ϖ, β²T/d = ϖ. As w_i² ≤ d ≤ r for all i, (d) for e-1 says: |v_l^TS^{e-1}k_i| ≲ 1 for l ≠ i, and |v_i^TS^{e-1}k_i| ≲ w_i ≤ √d. Write S = S^{e-1}, u_l = S^Tv_l; by (c) |u_l| ≤ (2m/r)^{1/2} ≤ √d.

**(3.10) Incoherence.** *Whp, for all j ∈ J_{e-1} and l ≤ n_{e-1}, l ≠ j: |u_j|² ≥ m/(2r) and |u_j·u_l| ≲ √d.* Condition on F_{n_{e-2}}. We have S = S^{(j)}+w_jv_jκ_j^T, where (S^{(j)},κ_j) is independent of v_j and |κ_j| ≤ 1. If epoch e-1 is a write epoch, κ_j = k_j and S^{(j)} = S^{e-2}+Σ_{t∈J_{e-1},t≠j}w_tv_tk_t^T, since w_t depends only on G_{e-1} and (v_t,k_t). If e-1 is an erase epoch, then with X_t = I-b_tk_tk_t^T, S = S^{e-2}∏X_t+4Σ_{t∈J_{e-1}}v_tκ_t^T, κ_t^T = k_t^T∏_{s∈J_{e-1},s>t}X_s; the b_t depend only on H and the keys, ‖X_t‖ ≤ 1, and S^{(j)} is S without the term 4v_jκ_j^T.

As w_j² = ϖd, 𝓘(e-1) gives ‖S^{(j)}‖ ≲ √(m/d)+√d ≲ √r, ‖S^{(j)}‖_F² = (1+O(ϖ))m, and |S^{(j)T}v_l| ≤ |u_l|+w_j|v_l·v_j| ≲ √d. By 1.3, |S^{(j)T}v_j|² differs from ‖S^{(j)}‖_F²/r by ≲ ‖S^{(j)}‖‖S^{(j)}‖_F/r ≲ √(rm)/r = ϖm/r, because m ≥ rd/(10L). Since u_j = S^{(j)T}v_j+w_jκ_j and w_j² = ϖd = ϖm/r, the first claim follows. Next

    u_j·u_l = v_j^TS^{(j)}S^{(j)T}v_l + w_jκ_j·S^{(j)T}v_l + w_j(v_l·v_j)(κ_j·S^{(j)T}v_j) + w_j²(v_l·v_j)|κ_j|².

v_j is independent of S^{(j)}S^{(j)T}v_l, so the first term is ≲ r^{-1/2}‖S^{(j)}‖|S^{(j)T}v_l| ≲ √d. The second: in a write epoch k_j is independent of S^{(j)T}v_l, so it is ≲ R_{e-1}√d/√d ≲ √d; in an erase epoch w_j = 4, and it is ≲ √d. The third is ≲ √d·r^{-1/2}·√d ≤ √d, and the fourth ≲ d/√r ≤ √d. ∎

Hence |û_j| = 2/|u_j| ≲ d^{-1/2}, u_j·û_j = 2, and |u_l·û_j| ≲ d^{-1/2} for l ≠ j.

**(3.11) The matrix H.** *Whp H is not replaced by 0, and for all i,l ≤ n_{e-1}*

    v_l^TSHk_i = ρ^e_il+O(ϖ)   and   |SHk_i| ≤ ϖ√(m/d).

By (3.8) and Markov, whp |𝓑_e| ≤ Q^{ς/2}(1+N_e) = ϖd (ς < κ); each j and each main i occurs in at most D pairs of 𝓑_e. Let H° be H before replacement. Then ‖H°‖_F² ≤ 4Σ(û_j·û_{j'})(k_i·k_{i'}), the sum being over pairs (i,j),(i',j') ∈ 𝓑_e. By (3.10), |û_j·û_{j'}| ≲ d^{-3/2} for j ≠ j' and ≲ 1/d for j = j'. So the sum is ≲ |𝓑_e|/d+|𝓑_e|²d^{-3/2}d^{-1/2} ≲ |𝓑_e|/d, which is ≤ η²/4 for large Q. Next,

    v_l^TSH°k_i = Σ_{(i',j)∈𝓑_e}[ (u_l·û_j)(k_{i'}·k_i)+(u_l·k_{i'})(û_j·k_i) ].

*First products.* If (i,l) ∈ 𝓑_e, it contributes 2 = ρ^e_il. The other pairs with j = l have i' ≠ i; they number ≤ D and contribute ≲ d^{-1/2} each. Pairs with j ≠ l contribute ≲ d^{-1/2} if i' = i (≤ D pairs) and ≲ 1/d otherwise. In total ≲ d^{-1/2}+|𝓑_e|/d = ϖ. *Second products.* i' is main, so |u_l·k_{i'}| = |v_l^TSk_{i'}| ≲ 1. And |û_j·k_i| = 2|v_j^TSk_i|/|u_j|² is ≲ 1/d for j ≠ i and ≲ d^{-1/2} for j = i (≤ D pairs). In total O(ϖ). For the second claim, |Sû_j| ≤ ‖S‖|û_j| ≲ √(m/d)d^{-1/2} and |Sk_{i'}| ≤ (2m/d)^{1/2}, so |SH°k_i| ≲ √(m/d)[ d^{-1/2}(1+|𝓑_e|d^{-1/2})+d^{-1/2}+|𝓑_e|/d ] = ϖ√(m/d). ∎

**(3.12) Products.** Condition on F_{n_{e-1}}, with ‖H‖_F ≤ η. *The gate.* Write K = (β/d)I+K', K' = (1-β/d)(I-(I-H)^{1/T}). Since |1-(1-h)^{1/T}| ≤ 2|h|/T for |h| ≤ 1/2, ‖K'‖_F ≤ 2η/T and |tr K'| ≤ 2√dη/T. By 1.4,

    b_t° = β+(d(d+2)/2)(k_t^TK'k_t-tr K'/d)+tr K',

so by 1.3 wvhp |b_t°-β| ≤ CL³dη/T ≤ β/2. Hence wvhp 0 ≤ b_t = b_t° ≤ 2β ≤ 1, and by 1.4 E[b_tk_tk_t^T] = K+O(Q^{-A}) for every A. The X_t = I-b_tk_tk_t^T, t ∈ J_e, are independent with ‖X_t‖ ≤ 1 and mean 𝖠+O(Q^{-A}), and 𝖠^q = (1-β/d)^q(I-H)^{q/T}.

*Claim.* Let P be the ordered product of the X_t over q ≤ T of the indices in J_e, all of them consecutive or with one omitted. Let M be a matrix with d columns and u,z ∈ R^d unit vectors, all independent of these X_t given F_{n_{e-1}}. Then wvhp

    |u^TPz-u^T𝖠^qz| ≤ ϖ/√d,   |u^TP-u^T𝖠^q| ≤ ϖ,   |MPz-M𝖠^qz| ≤ ϖ‖M‖_F/√d,   ‖MP-M𝖠^q‖_F ≤ ϖ‖M‖_F.

*Proof.* The hypothesis says that, given F_{n_{e-1}}, the triple (M,u,z) is independent of the family of these X_t.

*Passing to independent keys.* X_t is an even function of k_t, so this hypothesis alone does not make (M,u,z) independent of the keys k_t: M could contain the sign of a coordinate of k_t. But the four estimates concern only the joint law of (M,u,z) and the X_t. Given F_{n_{e-1}}, let k̃_t be independent uniform unit vectors, one for each factor, chosen independently of (M,u,z), and let X̃_t be formed from k̃_t as X_t is from k_t. Given F_{n_{e-1}}, the families (X̃_t) and (X_t) have the same law and each is independent of (M,u,z); so (M,u,z,(X̃_t)) and (M,u,z,(X_t)) have the same law. Hence it is enough to prove the estimates for the X̃_t. In other words, we may assume that, given F_{n_{e-1}}, the triple (M,u,z) is independent of the keys in the factors.

*Normalization.* The first two estimates are the last two for the 1×d matrix u^T, which has Frobenius norm 1. For M = 0 the last two are trivial. For M ≠ 0 put M' = (M^TM)^{1/2}/‖M‖_F. This is a d×d matrix with ‖M'‖_F = 1, and it is a function of M, so it inherits the independence. For every matrix or vector Z with d rows, ‖MZ‖_F² = tr(Z^TM^TMZ) = ‖M‖_F²‖M'Z‖_F². With Z = (P-𝖠^q)z and Z = P-𝖠^q, the last two estimates for M are those for M' multiplied by ‖M‖_F. So it is enough to prove the last two estimates when ‖M‖_F = 1 and M has at most d rows.

*The estimates.* Let P_{(s)} be the product of the first s factors, X^{(s)} = I-bkk^T the s-th factor, with its key k and gate b, and E_{s-1} the expectation given F_{n_{e-1}}, (M,u,z) and the keys of the first s-1 factors. Put Y_s = bMP_{(s-1)}kk^T𝖠^{q-s}. As E_{s-1}[bkk^T] = K+O(Q^{-A}) and 𝖠 = I-K,

    MP-M𝖠^q = Σ_sMP_{(s-1)}(X^{(s)}-𝖠)𝖠^{q-s} = -Σ_s(Y_s-E_{s-1}Y_s)+Δ.

‖MP_{(s-1)}‖_F ≤ ‖M‖_F = 1 because ‖X_t‖ ≤ 1, and ‖𝖠^{q-s}‖ ≤ 2. So ‖Δ‖_F ≤ 2T·C_AQ^{-A} for every A; this absolute bound uses ‖M‖_F = 1. Also ‖Y_s‖_F ≤ 2, and the dimensions are at most d ≤ Q, so 1.5 applies to the Y_s and to the Y_sz. MP_{(s-1)} is independent of k, so by 1.3 |MP_{(s-1)}k| ≲ 1/√d; by 1.1 |k^T𝖠^{q-s}z| ≲ d^{-1/2}. Thus the terms Y_sz are ≲ β/d, and 1.5 gives |MPz-M𝖠^qz| ≲ (√T+1)β/d+Q^{-A} = ϖ/√d, since β²T/d = ϖ and β = ϖ; the additive errors Q^{-A}, with A = 2 say, are ϖ/√d because d ≤ Q. Without z the terms are ≲ β/√d, and we obtain ‖MP-M𝖠^q‖_F ≲ (√T+1)β/√d+Q^{-A} = ϖ. ∎

Moreover (1-β/d)^q = 1-O(ϖ) for q ≤ T, and (I-H)^{q/T} = I-H_q with ‖H_q‖_F ≤ 2η = ϖ, H_T = H.

**Dynamics.** Let P be the product of all X_t, t ∈ J_e, in increasing order, P_{>t} the product over s > t, P_{<t} over s < t, and κ_t = P_{>t}^Tk_t. Then

    S^e = SP+𝖶,   𝖶 = 4Σ_{t∈J_e}v_tκ_t^T.

The X_t and κ_t depend only on F_{n_{e-1}} and the keys of J_e. So given these, the v_t (t ∈ J_e) are independent and uniform. We have |κ_t| ≤ 1; and for i ≤ n_e, t ≠ i: |κ_t·k_i| = |k_t·P_{>t}k_i| ≲ d^{-1/2} wvhp, because P_{>t}k_i depends only on F_{n_{e-1}}, k_i and keys k_s with s > t, and is independent of k_t. For i ∈ J_e, κ_i·k_i = k_i^TP_{>i}k_i = k_i^T𝖠^qk_i+O(ϖ) = 1+O(ϖ), by the Claim (P_{>i} is independent of k_i).

*Readouts of SP.* Let i,j ≤ n_e.

- i ≤ n_{e-1}. Given F_{n_{e-1}} and v_j, the X_t are unaffected, and u_j = S^Tv_j has |u_j| ≲ √d (by (c), or by 1.3 if j ∈ J_e). By the Claim, v_j^TSPk_i = (1-O(ϖ))(v_j^TSk_i-v_j^TSHk_i)+O(ϖ). If j ≤ n_{e-1}, (3.11) and (d) give v_j^TSPk_i = v_j^TSk_i-ρ^e_ij+O(ϖ)(1+w_i1{i=j}). If j ∈ J_e, then |v_j^TSHk_i| ≲ |SHk_i|/√r = ϖ, |v_j^TSk_i| ≤ 3 by (3.7), and the same formula holds with ρ^e_ij = 0.
- i ∈ J_e. Let P^{(i)} be P without the factor X_i; it is independent of k_i. Then

      Pk_i = P^{(i)}k_i-b_i(κ_i·k_i)P_{<i}k_i.

  By 1.3, |MP_{<i}k_i| ≲ ‖M‖_F/√d for M = u_j^T and M = S. As 0 ≤ b_i ≤ 2β = ϖ and |κ_i·k_i| ≤ 1, the contribution of the second term to v_j^TSPk_i, which may have either sign, has absolute value ≲ β|u_j|/√d, hence at most ϖ. By the Claim with q = T-1, u_j^TP^{(i)}k_i = (1-O(ϖ))(u_j·k_i-u_j^TH_{T-1}k_i)+O(ϖ), and |u_j^TH_{T-1}k_i| ≲ |H_{T-1}u_j|/√d = ϖ, since k_i is independent of H and u_j. With (3.7), v_j^TSPk_i = v_j^TSk_i+O(ϖ).

*Readouts of 𝖶.* Given the keys and v_j, the terms 4(v_j·v_t)(κ_t·k_i), t ≠ i,j, are ≲ Q^{-1/2}, and their squares have means adding up to ≲ T/Q; so by 1.5 the absolute value of their sum is at most ϖ, while the sum itself may have either sign. The term t = j ≠ i is 4κ_j·k_i, and |4κ_j·k_i| ≲ d^{-1/2} = ϖ. The term t = i is 4(v_i·v_j)(1+O(ϖ)) = w_i(v_i·v_j)+O(ϖ). So v_j^T𝖶k_i = w_i(v_i·v_j)1{i∈J_e}+O(ϖ). Together with the readouts of SP this proves (e), and so (d).

*(a).* ‖SP‖ ≤ ‖S‖ and ‖𝖶‖_F ≲ √T+1, by 1.5 given the keys; since T ≤ r ≲ m/d and T = ϖm, ‖S^e‖² ≲ m/d = m/n. By the Claim ‖SP-(1-O(ϖ))S(I-H)‖_F ≤ ϖ‖S‖_F, and ‖SH‖_F ≤ η‖S‖_F. So ‖S^e‖_F² = (1+O(ϖ))m.

*(b) and (c), columns.* For i ≤ n_e, the vectors 4v_t(κ_t·k_i), t ≠ i, are ≲ d^{-1/2}, so by 1.5 |𝖶k_i-4v_i1{i∈J_e}| ≲ √(T/d)+1 = ϖ√(m/d). (Here T/r = ϖ and m/d ≥ r/(10L).) For i ≤ n_{e-1}, the Claim and (3.11) give |SPk_i-(1-O(ϖ))Sk_i| ≤ ϖ√(m/d). For main i this proves (b). For new i ≤ n_{e-1}, Sk_i = w_iv_i+y with |y|² ≤ (1+ϖ)m/d and ϖw_i ≤ ϖ√d ≤ ϖ√(m/d), as r > d; this gives (c). For i ∈ J_e, SPk_i = SP^{(i)}k_i+O(ϖ√(m/d)), and by 1.3 |SP^{(i)}k_i|² ≤ ‖SP^{(i)}‖_F²/d+L³‖SP^{(i)}‖‖SP^{(i)}‖_F/d ≤ (1+ϖ)m/d.

*(c), rows.* S^{eT}v_j = P^Tu_j+𝖶^Tv_j. |P^Tu_j| ≤ |u_j|, and |u_j|² ≤ (1+ϖ)m/r by (c) for e-1 or, if j ∈ J_e, as in (H2). The vectors 4(v_t·v_j)κ_t, t ≠ j, are ≲ r^{-1/2}, so their sum is ≲ √(T/r)+1; the term t = j has norm ≤ 4. Since m/r ≥ d/(10L), all this is ϖ√(m/r).

So 𝓘(e) holds, and Proposition 3.4 is proved. ∎

### 3.8 Conclusion of Theorem 1 (first half) and Theorem 2(i)

Let D^e_ij = v_j^TS^ek_i. By Proposition 3.4, (3.6), (3.7) and (3.8), whp the following hold simultaneously. (Uses of (e) with i ≠ j have error O(ϖ). For w_i(v_i·v_j) with i ≠ j we use |w_i(v_i·v_j)| ≤ ϖw_i.)

*Main i, own signal.* D^0_ii = 1+D̂_ii+O(ϖ) with D̂_ii ≥ -1.5. By (e) for e = 1, D^1_ii ≥ 1+D̂_ii+2·1{D̂_ii ≤ -δ_1}-ϖ ≥ 1-δ_1-ϖ. For e ≥ 2 and main j, ρ^e_ij = 0, so D^E_ii ≥ 1-2δ_1.

*Main i ≠ main j.* D^1_ij ≤ D̂_ij-2·1{D̂_ij ≥ τ_0}+ϖ ≤ τ_0+ϖ, as D̂_ij ≤ 1.5. Later changes are O(ϖ). So D^E_ij ≤ τ_0+δ_1 = 1-9δ_1 < D^E_ii.

*Main i, j ∈ J_e.* D^e_ij = D^{e-1}_ij+O(ϖ), D^{e-1}_ij = v_j^TS^{e-1}k_i ≤ 1.5. If e < E, then D^{e+1}_ij ≤ D^{e-1}_ij-2·1{D^{e-1}_ij ≥ τ_0}+ϖ ≤ τ_0+ϖ, because by (b) the norm condition in Π_j holds. Later ρ's vanish. If e = E, let 𝒱 be the event that |S^{E-1}k_i|² ≤ (1+δ_1)m/d for all main i; it is F_{n_{E-1}}-measurable and holds whp. The probability that 𝒱 holds and some D^{E-1}_ij ≥ τ_0 with i main, j ∈ J_E is at most T_Emp_* ≤ 2μQ^{δ/6}Q^{-δ/2}μ^{-1} → 0. So in all cases D^E_ij ≤ τ_0+δ_1 < D^E_ii.

*i ∈ J_e.* By (3.7) and (e), D^e_ii ≥ w_i-1.5-ϖ(1+w_i). For j ≤ n_e, j ≠ i: D^e_ij ≤ 1.5+ϖ(1+w_i). (By (3.7), applicable since i ∈ J_e.) In later epochs ρ_ij = 0, as i is not main, so D_ii changes by O(ϖ)(1+w_i) and D_ij by O(ϖ). If j ∈ J_{e''} with e'' > e, then D^{e''-1}_ij ≤ 1.5+ϖw_i by (3.7), with later changes O(ϖ). Hence for every j ≠ i, D^E_ii-D^E_ij ≥ w_i-3-ϖ(1+w_i) > 0, because w_i ≥ 4.

So A holds whp, uniformly over m in (3.1). With Section 2 this proves the first half of Theorem 1 (mode W, where Q/(2L+2log μ) = M_write) and Theorem 2(i) (mode W for r ≤ d, where M_low = M_write; mode E for r > d, where Q/(2L+2log μ) = M_low). ∎

---

## 4. The ceilings

We treat two cases together. *Case W:* write-only schedules, ν = r, 𝖻 = 0. *Case E:* all causal schedules, ν = min(r,d), 𝖻 = 1. Always b_t ∈ [0,𝖻]. Put M_c = Q/(2L+log ν); this is M_write in case W and M_up in case E. We show sup_{m≥(1+δ)M_c}sup P(A) → 0. It is enough to treat δ ≤ 1.

Put M = ⌊(1+δ/2)M_c⌋. For large Q, M ≤ Q/L, Q/(3L) ≤ M, and M/d, M/r → ∞ (they are ≥ Q^κ/(3L)). Put a_r = (40L/r)^{1/2}, a_d = (40L/d)^{1/2}.

### 4.1 Uniform facts about random items

**(i) Covariance.** *Let η ∈ (0,1). There is c_0(η) > 0 such that whp λ_max(Σ_{i≤M}k_ik_i^T) ≤ 2M/d and λ_min(Σ_{i∈I}k_ik_i^T) ≥ (1-η)M/d for every I ⊂ [M] with |I| ≥ (1-c_0)M. The same holds for values, with r for d.* *Proof.* For symmetric B and a ¼-net 𝒩 of S^{d-1} with |𝒩| ≤ 9^d, ‖B‖ ≤ 2max_{u∈𝒩}|u^TBu|. For fixed u, 1.2 and Markov give |Σ_{i≤M}d(u·k_i)²-M| ≤ ηM/8 except with probability 2e^{-c(η)M}, and 9^de^{-c(η)M} → 0; so ‖(d/M)Σk_ik_i^T-I‖ ≤ η/4 whp. For fixed u and a fixed set I' of size ⌊c_0M⌋, 1.2 with θ = 1/4 gives P(Σ_{I'}d(u·k_i)² ≥ ηM/4) ≤ 2^{c_0M/2}e^{-ηM/16}. There are at most 9^d(2e/c_0)^{c_0M} pairs (I',u), so for c_0(η) small enough, whp λ_max(Σ_{I'}k_ik_i^T) ≤ ηM/(2d) for all |I'| ≤ c_0M. Subtract. ∎

**(ii) Flat combinations.** Fix T ≥ 1, η̂ ∈ (0,1/2). For a ∈ R^M put Z_a = Σa_iv_ik_i^T and 𝔽_T = {a : |a| ≤ 1, |a|_∞ ≤ T/√M}. *There is κ_0 = κ_0(T,η̂) > 0 such that whp ‖Z_a‖_F² ≤ 1+η̂ for all a ∈ 𝔽_T, and ‖P_UZ_a‖_F ≤ η̂ for all a ∈ 𝔽_T and all subspaces U ⊂ R^r with dim U ≤ κ_0n (P_U the orthogonal projection).*

*Proof.* Condition on keys with λ_max(Σk_ik_i^T) ≤ 2M/d. Let ζ = η̂/16. Round each a_i at random, without bias, to one of the two neighbouring points of (ζ/√M)ℤ. The result ã has |ã-a| ≤ ζ, |ã|_∞ ≤ 2T/√M and E ã = a. As a ↦ ‖BZ_a‖_F is convex for every linear B, it suffices to treat the ≤ (5T/ζ)^M = e^{O(Q/L)} grid vectors with |ã| ≤ 1+ζ, |ã|_∞ ≤ 2T/√M. Fix one, call it a. Let 𝖧 = Σa_i²k_ik_i^T; tr 𝖧 ≤ (1+ζ)² ≤ 2 and ‖𝖧‖ ≤ (4T²/M)(2M/d) = 8T²/d. Let Γ be an independent r×d matrix with independent N(0,2θ) entries, where θ = η̂Q/(256T²). Then by 1.1

    E_Ve^{θ‖Z_a‖_F²} = E_ΓE_Ve^{⟨Γ,Z_a⟩} ≤ E_Γexp((1/(2r))Σ_ia_i²|Γk_i|²) = det(I-(2θ/r)𝖧)^{-r/2} ≤ exp(θ tr 𝖧(1+16θT²/Q)),

because ‖(2θ/r)𝖧‖ ≤ 1/2 and -log(1-x) ≤ x+x² on [0,1/2]. As 16θT²/Q = η̂/16, P(‖Z_a‖_F² ≥ (1+ζ)²+η̂/2) ≤ e^{-θη̂/4} = e^{-c(η̂,T)Q}, which beats e^{O(Q/L)}. Also (1+ζ)²+η̂/2 ≤ 1+η̂. For the second claim let X ∈ R^{r×q}, ‖X‖ ≤ 1, q ≤ κ_0n. The same computation with a q×d Gaussian Γ, using |XΓk_i| ≤ |Γk_i|, gives E_Ve^{θ‖X^TZ_a‖_F²} ≤ e^{4θq/r}, so if κ_0 ≤ η̂²/64, P(‖X^TZ_a‖_F ≥ η̂/2) ≤ e^{-θη̂²/8}. The operator unit ball of R^{r×q} has an (η̂/8)-net of size ≤ (24/η̂)^{rq}, rq ≤ κ_0Q; for κ_0 small this is ≤ e^{θη̂²/32}. If X is an orthonormal frame of U and X' a net point near it, ‖X^TZ_a‖_F ≤ ‖X'^TZ_a‖_F+(η̂/8)·2 ≤ η̂. Take the union over q, X' and the grid. ∎

### 4.2 Constants and the deterministic consequence

Fix η' = δ/16, a_0 = κ/1000, ρ_0 = κ/20, η ≤ δ/100 (so η ≤ 1/12), η̂ = min(η√a_0/8, √a_0/2). Let ϑ ≤ 1/200 be such that (i) holds with c_0(η) ≥ 4ϑ. Let T = 2/√ϑ, T' = T/√a_0, κ_0 = κ_0(T',η̂) from (ii), q = ⌊κ_0n⌋. Let η_2 > 0 satisfy

    (4.1)   (1+1/η)η_2² ≤ ηa_0   (so η_2² ≤ a_0).

Whp (i) (for keys and values) and (ii) (with T',η̂; note 𝔽_T ⊂ 𝔽_{T'}) hold for the first M items. On this event let S ∈ R^{r×d} be **any** nonzero matrix, F = ‖S‖_F, σ = F/√Q, β_i = v_i^TSk_i, U the span of the top q left singular vectors, S' = P_US, S'' = S-S', F'' = ‖S''‖_F. Then ‖S''‖² ≤ F²/q.

**(4.2)** *At most 2ϑM indices i ≤ M have |β_i| > TF/√M.* Otherwise there are a sign ± and a set I' with |I'| = ⌈ϑM⌉ and ±β_i > TF/√M on I'. Let a = ±1_{I'}/√|I'| ∈ 𝔽_T. Then F√(1+η̂) ≥ ⟨S,Z_a⟩ > √|I'|TF/√M ≥ √ϑTF = 2F, a contradiction.

**(4.3)** *Let I ⊂ [M] with |β_i| ≤ TF/√M on I, and ρ² = Σ_Iβ_i². Then ρ ≤ max(√a_0F, √(1+η̂)F''+η̂F).* If ρ ≥ √a_0F, then a = β1_I/ρ ∈ 𝔽_{T'}, and ρ = ⟨S,Z_a⟩ = ⟨S'',Z_a⟩+⟨S',P_UZ_a⟩ ≤ √(1+η̂)F''+η̂F.

**(4.4)** *Let I be as in (4.3) with |I| ≥ (1-4ϑ)M. With x_+ = max(x,0):*

- *if F''² ≥ a_0F², some i ∈ I has (β_i)_+² ≤ (1+3η)(d/M)|S''k_i|²-ηF''²/M;*
- *if F''² < a_0F², some i ∈ I has (β_i)_+² ≤ 20a_0(d/M)|Sk_i|²-a_0F²/M.*

*Proof.* By (i), Σ_I|S''k_i|² ≥ (1-η)(M/d)F''², and likewise for S. If the first claim fails, ρ² > ((1+3η)(1-η)-η)F''² = (1+η-3η²)F''² ≥ (1+3η/4)F''². But (4.3) gives ρ ≤ F''max(1, √(1+η̂)+η̂/√a_0), and (√(1+η̂)+η̂/√a_0)² ≤ (1+η/16+η/8)² < 1+3η/4. If the second fails, ρ² > (20(1-η)-1)a_0F² > 9a_0F², but (4.3) gives ρ ≤ (√(1+η̂)+1/2)√a_0F < 3√a_0F. ∎

### 4.3 The late window

Let ℓ = ⌊ν^{1/2-η'}⌋ and m ≥ (1+δ)M_c; for large Q, m ≥ M+ℓ. Fix any schedule allowed in the case considered. *Old* items are i ≤ M; *late* items are j ∈ J = (m-ℓ,m]. From now on S = S_{m-ℓ}. The late items are independent of F_{m-ℓ}, hence of S and of the old items. Let

    𝒯 = { i ≤ M : |β_i| ≤ TF/√M,  |S^Tv_i|² ≤ (2/ϑ)F²/r }.

By (i), Σ_{i≤M}|S^Tv_i|² ≤ 2MF²/r; with (4.2), |[M]∖𝒯| ≤ 3ϑM.

**Proposition 4.1.** *Whp, if F > 0 there are i ∈ 𝒯, j ∈ J with k_j·k_i ≥ 0 and v_j^TSk_i ≥ β_i+η_2√Lσ.*

**Proposition 4.2.** *Whp: if A occurs, then F > 0, and for all i ∈ 𝒯, j ∈ J with k_j·k_i ≥ 0, (v_j-v_i)^TS_mk_i ≥ (v_j-v_i)^TSk_i-o(√Lσ).*

If both hold and A occurs, then for the pair of Proposition 4.1, (v_j-v_i)^TS_mk_i ≥ (η_2-o(1))√Lσ > 0, contradicting recall of i against j. So P(A) → 0, uniformly in m and the schedule, as all bounds below are uniform. This proves the second half of Theorem 1 and Theorem 2(ii). It remains to prove the propositions.

### 4.4 Proof of Proposition 4.1

Condition on F_{m-ℓ}, on the event of 4.2 and F > 0. The pairs (k_j,v_j), j ∈ J, are independent and uniform. We bound below the success probability of one j. Note Q/M ≤ 3L and ℓ ≥ Q^{κ/3} (as ν ≥ Q^κ, η' ≤ 1/16).

**(I) F''² < a_0F².** By (4.4) with I = 𝒯 choose i ∈ 𝒯 with (β_i)_+² ≤ 20a_0(d/M)|Sk_i|²-a_0F²/M; so Sk_i ≠ 0. Let y = (45a_0d/M)^{1/2}|Sk_i|. As M ≤ Q/L, η_2²Lσ² ≤ a_0LF²/Q ≤ a_0F²/M, so ((β_i)_++η_2√Lσ)² ≤ 2(β_i)_+²+2a_0F²/M ≤ y². For each j, k_j·k_i ≥ 0 has probability ≥ 1/2, independently of v_j·Sk_i ≥ y, which by 1.6 has probability ≥ exp(-(1+o(1))45a_0Q/(2M)) ≥ Q^{-70a_0}. Since 70a_0 < κ/3, some j succeeds whp.

**(II) F''² ≥ a_0F².** Let 𝖦 be the set of i ∈ 𝒯 satisfying the first inequality in (4.4). If |𝖦| < ϑM, then I = 𝒯∖𝖦 would contradict (4.4); so |𝖦| ≥ ϑM. For i ∈ 𝖦 the left side there is ≥ 0, so

    (4.5)   |S''k_i|² ≥ (η/2)F''²/d.

Let s_0 = ((1+6η)d/M)^{1/2}. By (x+y)² ≤ (1+η)x²+(1+1/η)y², (1+η)(1+3η) ≤ 1+6η, and (1+1/η)η_2²Lσ² ≤ ηa_0LF²/Q ≤ ηF''²/M (from (4.1)),

    (4.6)   (β_i)_++η_2√Lσ ≤ s_0|S''k_i|   for i ∈ 𝖦.

Let û_i = S''k_i/|S''k_i|. Call i ≠ i' in 𝖦 *neighbours* if û_i·û_{i'} > ρ_0.

**Lemma 4.3.** *There is a constant q_0 such that whp (over the old items), for every S as above there is 𝖦' ⊂ 𝖦 with |𝖦'| ≥ |𝖦|/2 such that every i ∈ 𝖦' has at most q_0 neighbours in 𝖦.*

*Proof.* If i' is a neighbour of i, (4.5) gives û_i^TS''k_{i'} ≥ ρ_0(η/2)^{1/2}F''/√d. Also ‖S''‖² ≤ F²/q ≤ F''²/(a_0q) ≤ 2F''²/(a_0κ_0n).

*Case d ≤ r* (n = d). Whp |k_i·k_{i'}| ≤ a_d for all old i ≠ i'. If i has a set I' of l neighbours, lρ_0²(η/2)F''²/d ≤ Σ_{i'∈I'}(û_i^TS''k_{i'})² ≤ λ_max(Σ_{I'}k_{i'}k_{i'}^T)|S''^Tû_i|² ≤ (1+la_d)2F''²/(a_0κ_0d). As a_d → 0, l ≤ 8/(a_0κ_0ρ_0²η). Take 𝖦' = 𝖦.

*Case d > r* (n = r). Let g_1 = ρ_0²ηa_0κ_0/128 and q_1 = ⌈16/g_1⌉. *Claim:* whp there are no R ≥ 1, disjoint I_1,…,I_R ⊂ [M] with |I_a| = q_1 and Rq_1 ≥ ϑM/8, unit vectors e_a ∈ R^r and S̃ ∈ R^{r×d} with ‖S̃‖_F ≤ 1, ‖S̃‖² ≤ 2/(a_0κ_0r), such that X := Σ_aΣ_{i∈I_a}e_a^TS̃k_i ≥ Rq_1ρ_0(η/(2d))^{1/2}. To see this, note that X is linear in S̃ and in each e_a. The admissible S̃ form a symmetric convex body in R^Q, with a ½-net in its own norm of ≤ 5^Q points; the unit ball of R^r has a ½-net of ≤ 5^r points; and sup X ≤ 4max X over the nets. For fixed S̃, e_a, I_a, X is a sum over distinct keys, sub-Gaussian by 1.1 with variance proxy (1/d)Σ_aq_1|S̃^Te_a|² ≤ 2Rq_1/(a_0κ_0rd). So P(X ≥ Rq_1ρ_0(η/(2d))^{1/2}/4) ≤ exp(-Rq_1ρ_0²ηa_0κ_0r/128) = exp(-g_1Rq_1r). The number of choices is ≤ 5^Q5^{rR}M^{Rq_1}, and rR log 5 ≤ g_1Rq_1r(log 5)/16; Rq_1log M ≤ Rq_1L ≤ g_1Rq_1r/8 for large Q; Q log 5 ≤ g_1Rq_1r/8 for large Q, as Rq_1r ≥ ϑMr/8 and M/d → ∞. So the union bound, also over R ≤ M, tends to 0.

Suppose the set 𝖰 of i ∈ 𝖦 with more than 3q_1 neighbours has |𝖰| > |𝖦|/2. Choose a maximal family of disjoint sets I_a ⊂ 𝖦, |I_a| = q_1, each consisting of neighbours of some i_a ∈ 𝖦; let 𝒟 be their union. By maximality every i ∈ 𝖦 has fewer than q_1 neighbours in 𝖦∖𝒟. If |𝒟| < |𝖰|/2, each i ∈ 𝖰∖𝒟 has at least 2q_1 neighbours in 𝒟, which gives at least |𝖰|q_1 neighbour pairs between 𝖦∖𝒟 and 𝒟; but each element of 𝒟 has fewer than q_1 neighbours outside 𝒟, which gives fewer than |𝒟|q_1 such pairs, a contradiction. So |𝒟| ≥ |𝖰|/2 ≥ ϑM/8 (and 𝒟 ≠ ∅), and S̃ = S''/F'' with e_a = û_{i_a} contradicts the claim. Take q_0 = 3q_1. ∎

*Success probability in case (II).* Let v be uniform on S^{r-1}, 𝓔_i = {v·û_i ≥ s_0} for i ∈ 𝖦', and p = P(𝓔_i), the same for all i. As s_0²r = (1+6η)Q/M → ∞ and s_0 → 0, 1.6 gives p ≥ exp(-(1+o(1))rs_0²/2). For non-neighbours |û_i+û_{i'}|² ≤ 2(1+ρ_0), so by 1.1 P(𝓔_i∩𝓔_{i'}) ≤ P(v·(û_i+û_{i'}) ≥ 2s_0) ≤ exp(-rs_0²/(1+ρ_0)). By Cauchy–Schwarz,

    P(∪𝓔_i) ≥ (|𝖦'|p)²/((1+q_0)|𝖦'|p+|𝖦'|²e^{-rs_0²/(1+ρ_0)}) ≥ ½min(|𝖦'|p/(1+q_0), p²e^{rs_0²/(1+ρ_0)}).

Now rs_0²/2 = (1+6η)Q/(2M) ≤ (1+7η)(L+½log ν)/(1+δ/2) ≤ (1-δ/4)(L+½log ν), since η ≤ δ/100 and δ ≤ 1; in particular rs_0² ≤ 3L. And |𝖦'| ≥ ϑM/2 = e^{L-O(log L)}. Hence

    ℓ|𝖦'|p ≥ exp((½-η')log ν+L-(1-δ/4)(L+½log ν)-o(L)) = exp((δ/4)L+(δ/8-δ/16)log ν-o(L)) → ∞,
    ℓp²e^{rs_0²/(1+ρ_0)} ≥ ℓexp(-rs_0²(ρ_0+o(1))) ≥ Q^{κ/3-3ρ_0-o(1)} → ∞,

as 3ρ_0 = 3κ/20 < κ/3. So ℓP(∪𝓔_i) → ∞.

For a late j write v = v_j. If ∪𝓔_i occurs, let i be the least index in 𝖦' for which 𝓔_i occurs. As S''k_i ∈ U^⊥, i is a function of P_{U^⊥}v. The law of v is invariant under P_Uv → -P_Uv, so given P_{U^⊥}v the event v·S'k_i ≥ 0 has probability ≥ 1/2. And k_j·k_i ≥ 0 has probability ≥ 1/2, independently. If all this happens, then v_j^TSk_i ≥ v_j^TS''k_i ≥ s_0|S''k_i| ≥ β_i+η_2√Lσ by (4.6). So each late j succeeds with conditional probability ≥ ¼P(∪𝓔_i), independently over j, and P(no success) ≤ exp(-¼ℓP(∪𝓔_i)) → 0. ∎

### 4.5 Proof of Proposition 4.2

Let W = max_{t∈J}|w_t|. Whp, for all t ∈ J:

- (E1) |v_t·v_s| ≤ a_r and |k_t·k_s| ≤ a_d for all s ∈ [M]∪J, s ≠ t (1.1);
- (E2) |S^Tv_t|² ≤ 50LF²/r (1.2 with B = SS^T);
- (E3) |v^TSk_t| ≤ a_d|S^Tv| for all v ∈ {v_i : i ≤ M}∪{v_s : s ∈ J}; k_t is independent of S and of all these v (1.1);
- (E4) for each sign, #{i ≤ M : ±k_t·k_i ≥ 1/√d} ≥ M/10; given k_t this number is binomial with success probability tending to P(N(0,1) ≥ 1) = 0.158…;
- (E5) all but ϑM indices i ≤ M satisfy |v_t^TSk_i|² ≤ (100/ϑ)Lσ²; indeed by (i) and (E2) Σ_{i≤M}(v_t^TSk_i)² ≤ (2M/d)(50LF²/r) = 100MLσ².

C_1, C_2, … depend only on the constants fixed above. By the choice of ℓ,

    (4.7)   ℓL^pa_r → 0 for every p;  in case E also ℓL^pa_d → 0 for every p.

**Readouts in the window.** Let 𝒱 = {v_i : i ∈ 𝒯}∪{v_s : s ∈ J} and X = max_{t∈J,v∈𝒱}|v^TS_{t-1}k_t|. By (E2), (E3) and the definition of 𝒯, |v^TSk_t| ≤ C_1Lσ for v ∈ 𝒱. As S_{t-1} = S+Σ_{s∈J,s<t}(w_sv_s-b_sS_{s-1}k_s)k_s^T,

    X ≤ C_1Lσ+a_dW(1+ℓa_r)+𝖻ℓa_dX,   hence by (4.7) X ≤ 2C_1Lσ+4a_dW.

**Final readouts.** For v ∈ 𝒱 and i ∈ 𝒯, v^TS_mk_i = v^TSk_i+Σ_{t∈J}(k_t·k_i)(w_tv·v_t-b_tv^TS_{t-1}k_t). So with 𝔢 := ℓa_ra_dW+𝖻ℓa_dX,

    (4.8)   |v_i^TS_mk_i-β_i| ≤ 𝔢,   |v_j^TS_mk_i-v_j^TSk_i-w_j(k_j·k_i)| ≤ 𝔢   (i ∈ 𝒯, j ∈ J).

**Bound on W.** Let A occur. We claim W ≤ C_3(Ld)^{1/2}σ. This is clear if W = 0. Otherwise let s ∈ J attain W. By (E4), (E5), |[M]∖𝒯| ≤ 3ϑM and 4ϑ < 1/10, there is i ∈ 𝒯 with sgn(w_s)k_s·k_i ≥ 1/√d and |v_s^TSk_i| ≤ C_2√Lσ. Also |β_i| ≤ TF/√M ≤ C_2√Lσ. Recall of i against s and (4.8) give W/√d ≤ 2C_2√Lσ+2𝔢. Here

    2𝔢 ≤ (W/√d)(2ℓa_ra_d√d+8𝖻ℓa_d²√d)+4C_1𝖻ℓa_dLσ = o(1)W/√d+o(σ)

by (4.7), since a_d√d = (40L)^{1/2} and a_d²√d = (40L)^{1/2}a_d. The claim follows.

If F = 0, then σ = 0, so W = 0; then S_{m-ℓ} = 0 and all later updates vanish, S_m = 0, contradicting A. So F > 0. Moreover a_dW ≤ C_4Lσ, X ≤ C_5Lσ, and by (4.7) 𝔢 ≤ ℓa_rC_4Lσ+𝖻ℓa_dC_5Lσ = o(σ).

**Sign of w_j.** Let A occur, j ∈ J, l ∈ 𝒯. Since S_mk_j = (1-b_j)S_{j-1}k_j+w_jv_j+Σ_{t∈J,t>j}(k_t·k_j)(w_tv_t-b_tS_{t-1}k_t),

    v_j^TS_mk_j ≤ X+w_j+𝔢,   v_l^TS_mk_j ≥ -X-|w_j|a_r-𝔢.

Recall of j against l gives w_j+a_r|w_j| > -2X-2𝔢, so w_j ≥ -C_6Lσ. If k_j·k_i ≥ 0, then by (E1) w_j(k_j·k_i) ≥ -C_6La_dσ = -o(σ). Inserting this in (4.8), (v_j-v_i)^TS_mk_i ≥ (v_j-v_i)^TSk_i-o(σ). ∎

*Remark.* The only difference between the two cases is the term 𝖻ℓa_dX: without erasing, the window may be as long as r^{1/2-η'} even if r is much larger than d. With erasing, windows of length √dQ^{δ/6} already suffice for repair when d < r ≤ d² (Section 3.7).

---

## 5. Corollaries

**The scales.** If r ≤ d, Λ = log r = log min(r,d). If d < r ≤ d², Λ = log d = log min(r,d). If r > d, Λ = max(log d, log r-log d) < log r. This gives the relations stated after the definition of the scales, and with Theorem 2 the exact capacity for r ≤ d².

**Corollary 3.** For fixed δ ∈ (0,1), Theorem 1 gives, for all large Q, a write-only schedule with P(A) ≥ 1/2 for every 2 ≤ m ≤ (1-δ)M_write, and P(A) < 1/2 for all m ≥ (1+δ)M_write and all write-only schedules. So (1-δ)M_write-1 ≤ C_write ≤ (1+δ)M_write+1. As δ is arbitrary, C_write = (1+o(1))M_write. In the same way Theorem 2 gives the bounds on C_all. Let r = d^{ρ+o(1)} and ℒ = log d. Then 2L+log r = (3ρ+2+o(1))ℒ, 2L+log min(r,d) = (2ρ+2+min(ρ,1)+o(1))ℒ, and for ρ > 1, 2L+Λ = (2ρ+2+max(1,ρ-1)+o(1))ℒ. For ρ ≤ 1 both M_low/M_write and M_up/M_write tend to 1 (for ρ = 1 by continuity: 2L+log r and 2L+log min(r,d) are both (5+o(1))ℒ). For 1 < ρ ≤ 2 both tend to (3ρ+2)/(2ρ+3), which has derivative 5/(2ρ+3)² > 0 and equals 8/7 at ρ = 2. For ρ > 2 the limits are (3ρ+2)/(3ρ+1) and (3ρ+2)/(2ρ+3). ∎

**Corollary 4.** Since log r < L, M_write > Q/(3L) = (4/(3 log 2))M_causal. Let 0 < δ < 0.92 < 4/(3 log 2)-1 and choose δ' ∈ (0,1) with 1+δ < (1-δ')4/(3 log 2). Then m = ⌊(1-δ')Q/(3L)⌋ satisfies (1+δ)M_causal ≤ m ≤ (1-δ')M_write for large Q, and by Theorem 1 a write-only schedule of this length has P(A) → 1. ∎

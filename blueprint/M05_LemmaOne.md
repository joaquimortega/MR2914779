# M05 — Lemma 1 (avoidability and the Wiener-type series)  [DRAFT 1, before review]

Paper: Lemma 1, p. 1992, quoted from Gardiner-Ghergu [8, p. 323] and Aikawa [1]. The paper gives no proof. Here: a direct, elementary proof that A is avoidable iff sigma{tau : W(A,tau) < oo} > 0.
It does not pass through minimal thinness (NOTEBOOK: the pointwise criterion of Aikawa is not used, nor proved).

Setting: d >= 3, B the open unit ball, S the sphere with surface measure sigma, A subset of B closed in B. Whitney cubes Q_k, side l_k, diam Q_k <= dist(Q_k,S) <= 4 diam Q_k, disjoint, union B, countable.
W(A,tau) = sum_k l_k^2 rho_k(tau)^{-d} cap(A cap Q_k), rho_k(tau) = dist(tau,Q_k) >= c l_k. cap = inf formula (M02), kernel |x|^{2-d}.
G = Green kernel of B (Tau Ceti `ballGreenKernel`), P = Poisson kernel w.r.t. sigma (`ballPoissonKernel`, integral 1). N0 = `newtonianKernel` = c_d |x|^{2-d}.
Avoidable: exists x in B \ A with harmonicMeasure B A x < 1 (definitions of MR2297888).

## Step 0. Bridge
A avoidable <=> exists v continuous superharmonic on B, 0 <= v <= 1, v = 1 on A, v(x0) < 1 for some x0 in B.
(=>) an upper function u with u(x0) < 1; min(u,1) on B \ A, 1 on A. Continuity at points of A: the lower limits of u on A are >= 1. Super-mean value at points of A: value 1, function <= 1. (<=) restrict v.
In the direction (<=) of the Lemma it is enough to build v continuous superharmonic, v >= 1 on A, v >= 0, v(x0) < 1 (x0 is then not in A).

## Step 1. Green estimates (d >= 3, x,y in B)
(G1) 0 <= G(x,y) <= N0(x-y).   (G2) G(x,y) <= C (1-|x|)(1-|y|)/|x-y|^d.   (G3) G(0,y) = c_d(|y|^{2-d}-1) >= c(1-|y|).
(G4) K(x,y) := G(x,y)/(1-|y|) for |y|<1, K(x,y) := P(x,y) for |y|=1 is continuous in y on closedBall minus {x}, >= 0, and lsc on the closed ball with value +oo at x. (-d/dn G = P.)
Explicit formula: with a = |x-y|^2, b = |x|^2|y|^2 - 2<x,y> + 1, b - a = (1-|x|^2)(1-|y|^2), G = c_d (a^{(2-d)/2} - b^{(2-d)/2}); so K = c_d (1+|y|)(1-|x|^2) * D(a,b), D(a,b) = (a^{-p}-b^{-p})/(b-a), p=(d-2)/2, D continuous for a,b>0, D(a,a) = p a^{-p-1}.
  D(a,b) <= p a^{-p-1} (mean value, a <= b) gives (G2) and (G4) at once.

## Step 2 (<=). W finite on a set of positive measure implies avoidable
T measurable, sigma(T) > 0, W <= M on T (exhaustion of {W < oo}; W is measurable in tau). h(x) = int_T P(x,.) dsigma, harmonic, 0 <= h <= 1, h(0) = sigma(T)/sigma(S).
For each k with A cap Q_k nonempty, K_k = closure(A cap Q_k) (compact, in B; cap: see M02, closed cubes or outer regularity) take mu_k with U^{mu_k} > 1 on K_k and |mu_k| <= 2 cap(A cap Q_k) + eps_k.
 Localize: replace the part of mu_k outside Q_k* (dilated cube) by C (its mass) uniform(Q_k*); average over a small ball: density, continuous potential, support in Q_k**, mass <= C(cap_k+eps_k), and N0-potential >= 1 on A cap Q_k.
 On Q_k: G >= c N0 on Q_k x Q_k** if the dilation is small [CHECK: G(x,y) >= c|x-y|^{2-d} when |x-y| <= C(1-|x|), from the formula: b >= a + c(1-|x|)^2 ]. So p_k = C G mu_k is continuous on closedBall, 0 on S, superharmonic, >= 1 on A cap Q_k.
H_k = sup_{Q_k} h <= C int_T l_k rho_k(tau)^{-d} dsigma. s = sum_k H_k p_k. s(0) <= C sum_k H_k l_k (cap_k + eps_k) <= C int_T W dsigma + small < oo (term of cubes near 0: finitely many, p_k(0) finite).
s finite and continuous on B: Harnack for the tails (p_k harmonic outside Q_k**) => locally uniform convergence. v := 1 - h + s >= 1 on A, >= 0, superharmonic, continuous.
Point x0: split s = s_1 + s_2, s_1 finite sum, s_2(0) < h(0)/2. On |x| = r mean of h = h(0), mean of s_2 <= s_2(0) < h(0)/2, s_1 < h(0)/4 uniformly for r near 1. So some x0 has s(x0) < h(x0), v(x0) < 1.

## Step 3 (=>), part 1. v is a limit of Green potentials of smooth densities   (replaces the Riesz decomposition, Weyl's lemma and Fatou)
Claim R: v continuous superharmonic on B, 0 <= v <= 1. There are f_n in C_c^oo(B), f_n >= 0, with G f_n -> v locally uniformly on B.
Proof. g(x) = |x|^{2-d} - 1 (>0 in B, harmonic off 0, 0 on S, < 0 outside). eps > 0, K large: w := min(v + eps, K g) in B \ {0}, w(0) = v(0)+eps, w := K g outside B. Near S, Kg < eps <= v+eps, so w = Kg there; near 0 and on |x| <= r (K large) w = v+eps.
 So w is continuous superharmonic on R^d (min of superharmonic functions; harmonic off a compact set of B). w_delta = w * radial mollifier: smooth, superharmonic, w_delta = Kg off a compact subset of B (mean value property).
 f := -Laplacian(w_delta) >= 0, in C_c^oo(B). G f and w_delta are continuous on the closed ball, 0 on S, same Laplacian (`laplacian_integral_ballGreenKernel_mul`, `continuousOn_integral_ballGreenKernel_mul`, `..._eq_zero_of_norm_eq_one`), so they are equal
 by the maximum principle. w_delta -> w uniformly on compacts; on |x| <= r w = v + eps. Diagonal: r_n -> 1, eps_n -> 0.  QED
 Needs: a smooth function with the super-mean value property has Laplacian <= 0.

## Step 4 (=>), part 2. The limit measure
lambda_n = (1-|y|) f_n dy on the closed ball; c lambda_n(B) <= G f_n(0) <= 2 by (G3): bounded masses; a subsequence converges weakly to a finite measure Lambda on closedBall 0 1 (Prokhorov / compactness).
Lebesgue decomposition on S: Lambda|_S = theta sigma + Lambda_s.
(4a) theta < 1 on a set of positive sigma measure. Otherwise v(x0) = lim int K(x0,y) dlambda_n >= int K(x0,y) dLambda (lsc, truncate K(x0,.) by constants) >= int_S P(x0,.) theta dsigma >= 1.
(4b) For cubes: chi_k continuous cutoff, 1 on Q_k*, support in Q_k** (bounded overlap, |y| < 1 there, 1-|y| ~ l_k). far_k(x) := int K(x,y)(1-chi_k(y)) dLambda(y), x in Q_k. For x in A cap Q_k, uniformly on Q_k,
   1 = v(x) = lim_n [ int G(x,y) chi_k f_n dy + int K(x,y)(1-chi_k) dlambda_n ]; the second converges to far_k(x) uniformly in x in Q_k (equicontinuity in x). If far_k <= 1-delta on Q_k then for large n int N0(x-y) chi_k f_n dy >= delta/2 on A cap Q_k,
   so cap(A cap Q_k) <= (C/delta) int chi_k f_n dy <= (C/(delta l_k)) lambda_n(chi_k) and in the limit   l_k cap(A cap Q_k) <= (C/delta) Lambda(chi_k).   (*)
(4c) For sigma-a.e. tau: |Lambda - theta(tau) sigma|(closedBall tau r) / r^{d-1} -> 0 (Besicovitch.ae_tendsto_rnDeriv for the part of Lambda in B, for Lambda_s, and Lebesgue points of theta).
   Then for a fixed aperture a: limsup over k with rho_k(tau) <= a l_k, l_k -> 0, of sup_{Q_k} far_k <= theta(tau): |far_k(x) - theta(tau) int_S P(x,.)(1-chi_k) dsigma| <= C int l_k (|y-tau|+l_k)^{-d} d|Lambda - theta(tau)sigma|(y) -> 0.
   Kernel lemma: m finite, m(B(tau,r))/r^{d-1} -> 0 => int l/(|y-tau|+l)^d dm -> 0 (dyadic shells or layer cake).

## Step 5 (=>), part 3. The set and the sum
T(j,m) := {tau in S : for all k with l_k < 2^-m and rho_k(tau) <= a l_k : far_k <= 1 - 1/j on Q_k}: a countable intersection of (complements of closed sets) or S, measurable. {theta < 1} is in the union of the T(j,m) up to a null set by (4c), so some
T(j,m) has positive measure; take T compact in it with sigma(T) > 0. Show int_T W dsigma < oo up to finitely many cubes:
 - cubes with dist(T,Q_k) <= a l_k (and l_k < 2^-m): (*) holds, int_T rho_k^{-d} dsigma <= C/l_k (rho_k >= c l_k), so the sum is <= C sum_k l_k cap_k <= (C/delta) sum_k Lambda(chi_k) <= C' Lambda(closedBall) < oo.
 - cubes with dist(T,Q_k) > a l_k: cap_k <= C l_k^{d-2}, int_T rho_k^{-d} dsigma <= C/dist(T,Q_k); sum <= C sum l_k^d/dist(T,Q_k) <= C int_{off} dy/dist(y,T). Polar coordinates y = (1-s) xi: for a large, s <= dist(xi,T) and dist(y,T) >= c dist(xi,T),
   so <= C int_{S \ T} dsigma(xi) (1/dist(xi,T)) int_0^{dist(xi,T)} ds = C sigma(S).
 - finitely many cubes with l_k >= 2^-m: each term is bounded on S (rho_k > 0).
So W < oo a.e. on T.  QED

## Remark (why a maximal function or differentiation is needed)
sum_k l_k G nu_k(y) <= C(1-|y|) is false (logarithm): A = {|y| <= 1-eps} has int W ~ log(1/eps).

## Dependencies
M01 (vendored superharmonic functions, bridge), M02 (capacity), M03 (Whitney cubes: rho_k, bounded overlap, comparison of sums with integrals), Tau Ceti GreenFunction/Ball, Representation/Ball, PoissonIntegral/Ball; Mathlib Besicovitch, Prokhorov.

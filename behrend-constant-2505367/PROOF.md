# Proof of the Behrend-type bound

This document proves the leading-coefficient bound stated in README, with a finite exact arithmetic certificate. The proof adapts the [two-state tower](https://github.com/Deldor14/open-math-agents/blob/901dc30a656092214809e79071587d9303dc5f4b/research/erdos142-geometry-dossiers/two-state-window/README.md) and [height proof](https://github.com/Deldor14/open-math-agents/blob/8387ad6134916ccf25ae3387a72315b3cd721883/research/erdos142-geometry-dossiers/clipped-state/README.md) of Deldor14. External review remains pending.

## Exact parameters and operator

Use I=[-3/8,5/8], J=[-5/4,3/4], K=I×J. The rational parameters are a=336557/500000, k=4679/16384, g=a(1/(2k)-2), e=-1711/1000000, h=1723/1000000, c=916/1000000, d0=-26/1000000, r=k+1/256, b=cr+d0. Define

    v(s,t) = gs+et                       if s<=1/4,
             (g+2a)s-a/2+et              if 1/4<=s<=k,
             et+256(s-k)(ht+b)           if k<=s<=r,
             (e+h)t+cs+d0                if s>=r.

Set p=(v-gs-et)/(2a). The pieces agree at their interfaces (in particular (g+2a)k=a/2 and b=cr+d0). Set A=v-a/3, B=A+2a(1/2+min(0,s)), D=2a/3-2v, E=D-4a max(0,min(1/4,s)). The positive operator is

$$ (Tf)(s,t)=\frac1{2a}\int_A^B f(z,s)\,dz+\frac1{4a}\int_E^D f(z,-2s)\,dz. $$

The rational checker verifies the corner inequalities on each of the five strips with breakpoints -3/8,0,1/4,k,r,5/8. All endpoint functions are multi-affine on these rectangles. Thus the state-domain and displacement inequalities hold throughout K.

## Continuous certificate from finite inequalities

Take n=32768, m=128, Q=2^22. The nodes are s_i=-3/8+i/n and t_j=-5/4+2j/m. Define f by bilinear interpolation of the strictly positive integer witness, stored t-major, index j(n+1)+i. Let L_s=n max |Δ_s f| and L_t=(m/2) max |Δ_t f|, computed over adjacent nodes. These bound the coordinate Lipschitz constants everywhere.

For an integral H(s,t)=integral_A^B f(z,u(s)) dz, on a grid rectangle the pure s derivative has Lipschitz constant at most

    L_s(A_s²+B_s²)+2 L_t |u_s|(|A_s|+|B_s|).

Indeed the child coordinate u=s or -2s is affine and lies inside a single interpolation strip on each s-cell. The integral is affine in u for fixed endpoints, and the two endpoint/child-coordinate cross terms are bounded by the displayed expression. The primitive is C1 in each endpoint and its derivative is Lipschitz in that endpoint. The second derivative along each coordinate exists almost everywhere, with the stated bound (equivalently partition at the finitely many knots). For the pure t derivative u is fixed, so the bound is L_s(A_t²+B_t²). Apply these bounds also to E,D, weighted by 1/(2a) and 1/(4a). The coefficients are bounded by evaluating corners of parameter strips: squares and absolute values of affine functions are convex. The exact checks give 7 L_s+11 L_t and (14/10^6)L_s for the pure s and t derivative Lipschitz constants of Tf.

The breakpoints of v and the child t interpolation knots are grid-aligned: child t indices are 56+i/512 and 128-2i/512, and their integer crossings occur at integer i. Thus on every grid rectangle chord interpolation in each coordinate introduces an absolute error at most M h²/8 for a derivative with Lipschitz constant M and interval length h. Successive interpolation has combined error at most

    err = ceil((7 L_s+11 L_t)/(8 n²))
        + ceil(14 L_s * 4/(10^6 * 8 m²)).

Here the interpolation of the first coordinate's error cannot increase its supremum. Because f is bilinear, nodal inequalities Tf >= λf+err, with λ=58050963/100000000, imply Tf>=λf everywhere.

At each node, the checker rounds lower integration endpoints up and upper endpoints down to the microgrid of spacing 1/(nQ). Empty inward-rounded intervals contribute zero, and all integrands are nonnegative. For a fixed t node, set P_i=sum_{j<i}(f_j+f_{j+1}) along s. At microgrid position iQ+r the primitive from the left boundary is

    (P_i Q² + 2 f_i Q r + (f_(i+1)-f_i) r²)/(2nQ²).

Subtract at the two inward endpoints. Interpolation of the child t coordinate has denominator 512. Each weighted integral is rounded down separately after multiplication by 500000/(2*336557) or 500000/(4*336557). These are exactly the operations in replay.cpp. With 0<f<=10^10 the prefixes are at most 2n*10^10, and the largest integral numerator times 500000 is bounded by 2n*10^10*Q²*512*500000<2^127. The actual run additionally enables undefined-behavior/overflow sanitization. Python computes the endpoint numerators and denominators using arbitrary-precision integers; integer division in the checker is on nonnegative quantities where floor is required. The final test is sum-err-ceil(λf)>=0 at every node. The frozen witness can be recreated by generate_exact.cpp starting from the constant vector; its generation is not a premise of the proof. The exact checker independently verifies positivity, the bound on values and all node inequalities. The recorded replay passes with minimum margin 4.

## Analytic implication

**1. Exact domain and volume.** With K=I×J and the exact parameters defined above, the shift v and p are continuous piecewise bilinear, hence Lipschitz on K. The Python Fraction checker checks all 12 corners (s=-3/8,0,1/4,k,r,5/8; t=-5/4,3/4): 0<=p<=max(0,s-1/4), p<1/4, A<=B and E<=D with A,B,E,D all in I, s,-2s in J. Multi-affinity on each rectangle extends the corner inequalities to all states. Define S_1(q)=(1/6,1/2), and S_(d+1)(q) by selecting a row y in (p(q),min(3/4+p(q),1/2+s)), excluding seam 1/2+p(q). For L use angular child x and state A0 q + b0(2y-1/3); for H use angular child τ-2x and state -2A0 q + b0(8/3-4y), where A0(s,t)=(gs+et,s), b0=(a,0), τ=(1/2,...,1/2). Every successor is in K by the corner checks (the actual successor ranges are the intervals given above). Both angular maps preserve Haar measure, so Fubini and substitution give exactly the operator T defined above, with V_1=1/3. All sets are Borel by finite recursion. If a bounded strictly positive f has Tf>=λf, the constant seed dominates f/(3 sup f); positivity gives V_d(0)>=(f(0)/(3 sup f)) λ^(d-1).

**2. Geometry, all exceptional cases.** For three states of vector sum zero, the corresponding S_d sets cannot contain three points summing to τ. At d=1 this follows from the terminal interval. Otherwise the positive real rows have sum <3/2 by the affine cap and hence sum 1/2 if they sum to 1/2 modulo one. All three are L, their updated states sum to zero, and their angular children still sum to τ, contradicting induction.

At fixed depth d trim every nonterminal chart by ε at its lower edge, seam and upper edge (keep terminal unchanged); their volumes increase to the full volume as ε decreases, since every included row satisfies strict inequalities. Follow a modular AP from the common root along ordinary real midpoints in common branches until the first exception. Along this prefix the angular children remain modular APs and the states ordinary vector APs, since branch maps are affine. With the max norm, endpoint state differences satisfy ||Δq_(i+1)||<=2||A0|| ||Δq_i||+4||b0|| |Δy_i|. Thus for fixed depth choose a finite M>0 with ||Δq_i||<=M max_(j<i)|Δy_j| (no uniform contraction needed). Let Lp be a finite Lipschitz constant of p.

If the first exception is negative carry y_X+y_Z=2y_Y-1 with L,H,L roles, the angular children sum to τ, and their states sum to A0(q_X+q_Z-2q_Y)+b0[2(y_X+y_Z)-4y_Y+2]=0, impossible by target exclusion. For any wrong role, the trimmed windows imply 2p_Y-p_X-p_Z>=4ε: if Y is L use y_Y<=1/2+p_Y-ε and endpoints >=p_X+ε,p_Z+ε; if an endpoint is H use y_endpoint>=1/2+p_endpoint+ε, the other >=p_other+ε, and y_Y<=3/4+p_Y-ε. Since q_Y is the midpoint, this forces Lp||Δq_i||>=4ε, hence an earlier ordinary separated coordinate (or impossible if Lp=0). If instead an ordinary midpoint crosses a seam, two of the three y-p(q) values differ by >=2ε, so |Δy_i|+Lp||Δq_i||>=2ε. Some coordinate up through i has separation >=2ε/(1+Lp M). At positive carry y_X+y_Z=2y_Y+1 the squared row defect is (Δy_i)^2/2+2y_Y+1/2>=1/2. Terminal rows have only ordinary midpoints.

Choose δ=min(1, 4ε/max(1,Lp M), 2ε/(1+Lp M)) and 0<ρ<1 with 2ρ/(1-ρ)<δ²/4. Height F is the sum over successive chart coordinates of ρ^i y_i². In each exceptional case there is an index j of gain >=ρ^j δ²/2 with preceding nonnegative terms; later terms can cost at most 2ρ^(j+1)/(1-ρ). Thus defect is uniformly positive at fixed d. In a fully ordinary common-branch AP the height defect is exactly Σ ρ^i(Δy_i)²/2. Physical differences at modulus K0=2^d satisfy ||K0(X_i-Z_i)||_T<=K0|Δy_i|, because the preceding common branch multiplier is ±2^h, h<=d, dividing K0. In exceptional cases the sum of squared torus norms is <=d/4. Scale F by a finite constant to obtain a bounded nonnegative potential with defect >=Σ||K0(X_i-Z_i)||_T². This proves the needed geometric hypothesis for step 61, without assuming Lipschitz constant 1 or convex p.

**3. Self-contained probabilistic integer bridge.** Fix any measurable block B⊂T^d of measure μ>0 with bounded potential 0<=F<=M0 and positive integer modulus K0 as above. Use k independent product coordinates (dimension D=kd), potential G=sum of k copies of F, product volume μ^k. Pick θ,α independently Haar in T^D and map n∈[N] to X_n=nθ+α. Each X_n is uniform, and for distinct x,z the pair (X_x,X_z) is independent Haar (the integer linear map has determinant x-z≠0 and is surjective). For each bin of G of width η=(1/32)N^(-2/D), keep those n with X_n∈B^k in that bin. Any 3-AP in one bin has defect <=2η, so all D endpoint coordinate distances at modulus K0 are <=sqrt(2η). Conditional on X_x, K0(X_x-X_z) is uniform Haar; the probability X_x∈B^k and this closeness holds is μ^k(2sqrt(2η))^D = μ^k 2^(-D)/N. Thus over all bins the expected total vertex count is N μ^k and expected number of monochromatic APs is at most N μ^k 2^(-D) (at most N² integer APs). Some choice of θ,α has vertices minus APs >=N μ^k/2. Delete one point per AP in each bin and pigeonhole among at most 1+kM0/η bins (or one additional bin for endpoint conventions). Consequently r_3(N)>=N μ^k/[2(2+32kM0 N^(2/D))]. Optimizing integer k~sqrt(2 log_2 N/(d log_2(1/μ))) for μ<1 gives C4c<=2 sqrt(2 log_2(1/μ)/d). No coprimality requirement, no deterministic digit encoding, no uniform control of M0 or K0 as d varies: d and trim are fixed before N→∞. This gives the leading coefficient only, not Deldor14's additional logarithmic prefactor.

Apply the bridge to the trimmed step-61 root block, send ε→0 at fixed d, then d→∞ using V_d(0)>=const λ^(d-1). Hence, by the operator certificate just established, C4c<=2 sqrt(2 log_2(100000000/58050963))≈2.5053671905164077. 

## Strict rounding

For x>1, z=(x-1)/(x+1), the first 50 terms of 2 sum_{j>=0} z^(2j+1)/(2j+1) bound log(x) from below, and adding 2 z^101/(101(1-z²)) bounds it from above. Apply this to x=10^8/58050963 and x=2. The exact rational test in log_bound.py proves 8 log(x)/log(2)<(2.5053671906)^2. This gives the strict rounded-up bound without relying on displayed decimal approximations. □

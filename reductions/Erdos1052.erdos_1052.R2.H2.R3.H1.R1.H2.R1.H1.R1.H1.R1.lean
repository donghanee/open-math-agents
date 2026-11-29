import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H1_R1
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Binary shifts at several dyadic scales. The single-scale weight in
R2.H2.R3.H1.R1.H1.R3.H1.R2 is applied here to prime powers at many scales.
Pigeonholing two fractional parts at once localizes the remaining forks. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H1_R1_H1_R1
open scoped BigOperators Classical
open Finset


private theorem nearby_scales (m : ℕ) (hm : 0 < m) (x y : ℝ) :
    ∃ k ≤ m*m, ∃ u v : ℤ,
      |((k:ℝ)+1)*x-u| < 1/(m:ℝ) ∧ |((k:ℝ)+1)*y-v| < 1/(m:ℝ) := by
  let bucket (z : ℝ) : Fin m := ⟨⌊(m:ℝ)*Int.fract z⌋₊, by
    apply (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _))).mpr
    simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one z) (show (0:ℝ) < m by exact_mod_cast hm)⟩
  let f (j : Fin (m*m+1)) := (bucket ((j:ℝ)*x), bucket ((j:ℝ)*y))
  obtain ⟨i,j,hij,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have sorted : ∃ i j : Fin (m*m+1), i < j ∧ f i=f j := by
    rcases lt_or_gt_of_ne hij with h|h
    · exact ⟨i,j,h,eq⟩
    · exact ⟨j,i,h,eq.symm⟩
  obtain ⟨i,j,lt,same⟩ := sorted
  let k := (j:ℕ)-(i:ℕ)-1
  have kj : k+1+(i:ℕ)=(j:ℕ) := by dsimp [k]; have := Fin.mk_lt_mk.mp lt; omega
  have kr : (k:ℝ)+1+(i:ℝ)=(j:ℝ) := by exact_mod_cast kj
  have close (z : ℝ) (h : bucket ((i:ℝ)*z) = bucket ((j:ℝ)*z)) :
      ∃ u : ℤ, |((k:ℝ)+1)*z-u| < 1/(m:ℝ) := by
    let a := (i:ℝ)*z
    let b := (j:ℝ)*z
    have boxes : ⌊(m:ℝ)*Int.fract a⌋₊ = ⌊(m:ℝ)*Int.fract b⌋₊ := congrArg Fin.val h
    have h₁ := Nat.lt_floor_add_one ((m:ℝ)*Int.fract a)
    have h₂ := Nat.lt_floor_add_one ((m:ℝ)*Int.fract b)
    have h₃ := Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) (Int.fract_nonneg a))
    have h₄ := Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) (Int.fract_nonneg b))
    rw [boxes] at h₁ h₃
    have diff : |Int.fract b-Int.fract a| < 1/(m:ℝ) := by
      apply (lt_div_iff₀ (show (0:ℝ) < m by exact_mod_cast hm)).mpr
      calc
        _ = |(Int.fract b - Int.fract a)*(m:ℝ)| := by
          rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
        _ < 1 := abs_lt.mpr ⟨by nlinarith,by nlinarith⟩
    refine ⟨⌊b⌋-⌊a⌋,?_⟩
    have hba : b-a=((k:ℝ)+1)*z := by dsimp [a,b]; rw [←kr]; ring
    rw [←hba,Int.cast_sub]
    convert diff using 2
    unfold Int.fract
    ring
  obtain ⟨u,hu⟩ := close x (congrArg Prod.fst same)
  obtain ⟨v,hv⟩ := close y (congrArg Prod.snd same)
  exact ⟨k,by have := j.isLt; dsimp [k]; omega,u,v,hu,hv⟩

/-- Simultaneous additivity of the ceilings up to scale m² forces a child
close to the next integer or the sum close to the preceding integer. -/
theorem phase_alternative (m : ℕ) (hm : 1 ≤ m) (x y : ℝ)
    (noCarry : ∀ k ≤ m*m, ⌈(k:ℝ)*x⌉+⌈(k:ℝ)*y⌉ = ⌈(k:ℝ)*(x+y)⌉) :
    let a := (⌈x⌉ : ℝ)-x
    let b := (⌈y⌉ : ℝ)-y
    a < 1/(m:ℝ) ∨ b < 1/(m:ℝ) ∨ (1-2/(m:ℝ) < a+b ∧ a+b < 1) := by
  dsimp only
  have h := noCarry 1 (by nlinarith)
  simp only [Nat.cast_one,one_mul] at h
  have cap : (⌈x⌉:ℝ)-x+((⌈y⌉:ℝ)-y) < 1 := by
    have he := Int.ceil_eq_iff.mp h.symm
    push_cast at he
    linarith
  by_contra! bad
  obtain ⟨ax,ay,rest⟩ := bad
  have low : (⌈x⌉:ℝ)-x+((⌈y⌉:ℝ)-y) ≤ 1-2/(m:ℝ) := by
    by_contra! hh
    exact (not_le_of_gt cap) (rest hh)
  obtain ⟨k,hk,u,v,hu,hv⟩ := nearby_scales m hm x y
  rw [abs_lt] at hu hv
  have pos : 0 < 1/(m:ℝ) := by positivity
  have upper (z : ℝ) (w : ℤ)
      (hh : -(1/(m:ℝ)) < ((k:ℝ)+1)*z-w ∧ ((k:ℝ)+1)*z-w < 1/(m:ℝ))
      (h1 : 1/(m:ℝ) ≤ (⌈z⌉:ℝ)-z) (h2 : (⌈z⌉:ℝ)-z ≤ 1-1/(m:ℝ)) :
      ⌈(k:ℝ)*z⌉=w-⌈z⌉+1 := by
    apply Int.ceil_eq_iff.mpr
    push_cast
    constructor <;> nlinarith
  have xx := upper x u hu ax (by linarith)
  have yy := upper y v hv ay (by linarith)
  rw [show 2/(m:ℝ)=1/m+1/m by ring] at low
  have zz : ⌈(k:ℝ)*(x+y)⌉=(u-⌈x⌉)+(v-⌈y⌉)+1 := by
    apply Int.ceil_eq_iff.mpr
    push_cast
    constructor <;> nlinarith [hu.1,hu.2,hv.1,hv.2]
  have hc := noCarry k hk
  rw [xx,yy,zz] at hc
  omega


open Finset
private theorem rounding_majorant (k : ℕ) (l : List ℕ) : l.prod^k ≤ 2^(l.map (fun q => Nat.clog 2 (q^k))).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons, pow_add, mul_pow]
    exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) (p^k)) ih

section

variable {w : ℕ → ℕ} {k : ℕ}

private theorem weight_mul (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (fun q => Nat.clog 2 (q^k))).sum)
    {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (x*y) = w x + w y := by
  rw [shape, shape, shape]
  simpa using ((Nat.perm_primeFactorsList_mul hx hy).map (fun q => Nat.clog 2 (q^k))).sum_eq

private theorem weight_prime (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (fun q => Nat.clog 2 (q^k))).sum)
    {p : ℕ} (hp : p.Prime) : w p = Nat.clog 2 (p^k) := by
  simp [shape, Nat.primeFactorsList_prime hp]

private theorem le_weight_power (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (fun q => Nat.clog 2 (q^k))).sum)
    {n : ℕ} (hn : n ≠ 0) : n^k ≤ 2^(w n) := by
  rw [shape]
  simpa [Nat.prod_primeFactorsList hn] using rounding_majorant k n.primeFactorsList

private theorem shift_bound (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (fun q => Nat.clog 2 (q^k))).sum)
    (p : ℕ) : Nat.clog 2 (p^k) ≤ w (1+p) :=
  (Nat.clog_le_iff_le_pow (by decide)).mpr
    ((Nat.pow_le_pow_left (by omega : p ≤ 1+p) k).trans (le_weight_power shape (by omega)))

private theorem weight_prod (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (fun q => Nat.clog 2 (q^k))).sum)
    (S : Finset ℕ) (f : ℕ → ℕ) (hn : ∀ p ∈ S, f p ≠ 0) :
    w (∏ p ∈ S, f p) = ∑ p ∈ S, w (f p) := by
  induction S using Finset.induction_on with
  | empty => simp [shape]
  | @insert p S h ih =>
    have hS : ∀ q ∈ S, f q ≠ 0 := fun q hq => hn q (mem_insert_of_mem hq)
    rw [prod_insert h, sum_insert h, weight_mul shape (hn p (mem_insert_self _ _))
      (prod_ne_zero_iff.mpr hS), ih hS]

private theorem weight_two_pow (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (fun q => Nat.clog 2 (q^k))).sum)
    (a : ℕ) : w (2^a) = a*k := by
  induction a with
  | zero => simp [shape]
  | succ a ih =>
    rw [pow_succ, weight_mul shape (by positivity) (by decide), ih, weight_prime shape Nat.prime_two]
    rw [Nat.clog_pow 2 k (by decide), Nat.succ_mul]

private theorem weight_balance (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (fun q => Nat.clog 2 (q^k))).sum)
    {c a V : ℕ} {S : Finset ℕ} (hc : c ≠ 0) (hV : V ≠ 0)
    (hp : ∀ p ∈ S, p.Prime)
    (bal : (2^a+1)*V*(∏ p ∈ S, (1+p)) = 2^(a+1)*c*(∏ p ∈ S,p)) :
    w (2^a+1) + w V + (∑ p ∈ S, w (1+p)) = (a+1)*k+w c+(∑ p ∈ S, Nat.clog 2 (p^k)) := by
  have h := congrArg w bal
  have hP : (∏ p ∈ S, p) ≠ 0 := prod_ne_zero_iff.mpr (fun p h => (hp p h).ne_zero)
  have hQ : (∏ p ∈ S, (1+p)) ≠ 0 := prod_ne_zero_iff.mpr (fun p _ => by omega)
  rw [weight_mul shape (x := (2^a+1)*V) (mul_ne_zero (by positivity) hV) hQ,
      weight_mul shape (x := 2^a+1) (by positivity) hV, weight_mul shape (x := 2^(a+1)*c) (mul_ne_zero (by positivity) hc) hP,
      weight_mul shape (x := 2^(a+1)) (by positivity) hc, weight_two_pow shape,
      weight_prod shape S (fun p => 1+p) (fun _ _ => by omega),
      weight_prod shape S (fun p => p) (fun p h => (hp p h).ne_zero)] at h
  have primes : (∑ p ∈ S, w p) = ∑ p ∈ S, Nat.clog 2 (p^k) :=
    sum_congr rfl (fun p hs => weight_prime shape (hp p hs))
  omega


/-- The bound depends on the odd core and the scale, independently of the
binary exponent and the simple-prime set. -/
theorem scaled_budget (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (fun q => Nat.clog 2 (q^k))).sum)
    {c a V : ℕ} {S : Finset ℕ} (hc : c ≠ 0) (hV : V ≠ 0)
    (hp : ∀ p ∈ S, p.Prime)
    (bal : (2^a+1)*V*(∏ p ∈ S, (1+p)) = 2^(a+1)*c*(∏ p ∈ S,p)) :
    (S.filter (fun p => Nat.clog 2 (p^k) < w (1+p))).card ≤ k-1+w c-w V := by
  by_cases hk : k=0
  · subst k
    have wz : ∀ n, w n=0 := by intro n; simp [shape]
    simp [wz]
  have h := weight_balance shape hc hV hp bal
  have seed : a*k+1 ≤ w (2^a+1) := by
    have hz := le_weight_power shape (show 2^a+1 ≠ 0 by positivity)
    have strict := Nat.pow_lt_pow_left (Nat.lt_succ_self (2^a)) hk
    rw [←pow_mul] at strict
    exact Nat.succ_le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (strict.trans_le hz))
  have cost : (∑ p ∈ S, Nat.clog 2 (p^k)) + (S.filter (fun p => Nat.clog 2 (p^k) < w (1+p))).card ≤
      ∑ p ∈ S, w (1+p) := by
    rw [Finset.card_filter, ← Finset.sum_add_distrib]
    apply sum_le_sum
    intro p _
    split <;> have := shift_bound shape p <;> omega
  rw [Nat.add_mul,one_mul] at h
  omega

private theorem clog_product_le (r s k : ℕ) :
    Nat.clog 2 ((r*s)^k) ≤ Nat.clog 2 (r^k)+Nat.clog 2 (s^k) := by
  rw [Nat.clog_le_iff_le_pow (by decide),mul_pow,pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)

theorem no_carry_at_fork (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (fun q => Nat.clog 2 (q^k))).sum)
    {p r s v : ℕ} (hr : r.Prime) (hs : s.Prime) (fork : 1+p = 2^v*(r*s))
    (zero : w (1+p) ≤ Nat.clog 2 (p^k)) :
    Nat.clog 2 (r^k)+Nat.clog 2 (s^k)=Nat.clog 2 ((r*s)^k) := by
  have rounded : w (1+p) = v*k+(Nat.clog 2 (r^k)+Nat.clog 2 (s^k)) := by
    rw [fork,weight_mul shape (by positivity) (mul_ne_zero hr.ne_zero hs.ne_zero),
      weight_two_pow shape,weight_mul shape hr.ne_zero hs.ne_zero,weight_prime shape hr,weight_prime shape hs]
  have upper : Nat.clog 2 (p^k) ≤ v*k+Nat.clog 2 ((r*s)^k) := by
    apply (Nat.clog_le_iff_le_pow (by decide)).mpr
    calc
      p^k ≤ (1+p)^k := Nat.pow_le_pow_left (by omega) _
      _ = 2^(v*k)*(r*s)^k := by rw [fork,mul_pow,pow_mul]
      _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)
  rw [rounded] at zero
  exact Nat.le_antisymm (by omega) (clog_product_le r s k)

end

private theorem rounded_log (k r : ℕ) (hr : 1 ≤ r) :
    ⌈(k:ℝ)*Real.logb 2 (r:ℝ)⌉ = (Nat.clog 2 (r^k) : ℤ) := by
  have h := Real.natCeil_logb_natCast 2 (r^k)
  push_cast at h
  rw [Real.logb_pow] at h
  have pos := mul_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    (Real.logb_nonneg (by norm_num : (1:ℝ)<2) (show (1:ℝ)≤r by exact_mod_cast hr))
  rw [←Int.natCast_ceil_eq_ceil pos]
  exact_mod_cast h

/-- For every fixed resolution there is an explicit core-dependent bound
on the exceptions. The same exceptional set works for every binary shift
in S, regardless of its power-of-two multiplier. -/
theorem localize_binary_shifts {a c V m : ℕ} {S : Finset ℕ}
    (hc : c ≠ 0) (hV : V ≠ 0) (hm : 1 ≤ m) (hp : ∀ r ∈ S, r.Prime)
    (bal : (2^a+1)*V*(∏ p ∈ S, (1+p)) = 2^(a+1)*c*(∏ p ∈ S,p)) :
    let w := fun k (n : ℕ) => (n.primeFactorsList.map (fun q => Nat.clog 2 (q^k))).sum
    let gap := fun q : ℕ => (Nat.clog 2 q : ℝ)-Real.logb 2 (q:ℝ)
    ∃ E ⊆ S, E.card ≤ ∑ k ∈ Finset.range (m*m+1), (k-1+w k c-w k V) ∧
      ∀ p ∈ S, p ∉ E → ∀ r ∈ S, ∀ s ∈ S, ∀ v : ℕ, 1+p=2^v*(r*s) →
      gap r < 1/(m:ℝ) ∨ gap s < 1/(m:ℝ) ∨
      (1-2/(m:ℝ)<gap r+gap s ∧ gap r+gap s<1) := by
  classical
  let w := fun k (n : ℕ) => (n.primeFactorsList.map (fun q => Nat.clog 2 (q^k))).sum
  let bad := fun k => S.filter (fun p => Nat.clog 2 (p^k) < w k (1+p))
  let R := Finset.range (m*m+1)
  let E := R.biUnion bad
  have inside : E ⊆ S := by
    intro p h
    obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp h
    exact (Finset.mem_filter.mp hk).1
  have budget (k : ℕ) : (bad k).card ≤ k-1+w k c-w k V :=
    scaled_budget (k:=k) (w:=w k) (fun _ => rfl) hc hV hp bal
  refine ⟨E,inside,(Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun k _ => budget k))),?_⟩
  intro p pS outside r rS s sS v fork
  have pr := hp r rS
  have ps := hp s sS
  let x := Real.logb 2 (r:ℝ)
  let y := Real.logb 2 (s:ℝ)
  have xy : Real.logb 2 ((r*s:ℕ):ℝ) = x+y := by
    dsimp [x,y]; rw [Nat.cast_mul,Real.logb_mul (by exact_mod_cast pr.ne_zero) (by exact_mod_cast ps.ne_zero)]
  have clean (k : ℕ) (hk : k ≤ m*m) : ⌈(k:ℝ)*x⌉+⌈(k:ℝ)*y⌉=⌈(k:ℝ)*(x+y)⌉ := by
    have notBad : p ∉ bad k := fun h => outside (Finset.mem_biUnion.mpr
      ⟨k,Finset.mem_range.mpr (by omega),h⟩)
    have zero : w k (1+p) ≤ Nat.clog 2 (p^k) := le_of_not_gt (fun h => notBad (Finset.mem_filter.mpr ⟨pS,h⟩))
    have e := no_carry_at_fork (w:=w k) (fun _ => rfl) pr ps fork zero
    dsimp only [x,y] at xy ⊢
    rw [←xy,rounded_log k r pr.pos,rounded_log k s ps.pos,rounded_log k (r*s) (Nat.mul_pos pr.pos ps.pos)]
    exact_mod_cast e
  have loc := phase_alternative m hm x y clean
  have xr : ⌈x⌉=(Nat.clog 2 r : ℤ) := by simpa [x] using rounded_log 1 r pr.pos
  have yr : ⌈y⌉=(Nat.clog 2 s : ℤ) := by simpa [y] using rounded_log 1 s ps.pos
  dsimp only at loc
  rw [xr,yr] at loc
  simpa only [Int.cast_natCast,x,y] using loc

/-- Bound the forks with a child just below a power of two. The resolution may depend on the odd core. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ m : ℕ, 1 ≤ m ∧ ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
    5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
    (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
    u*(∏ p ∈ S,(1+p))=(2*b)*(∏ p ∈ S,p) →
    let d := fun q : ℕ => (Nat.clog 2 q : ℝ)-Real.logb 2 (q:ℝ)
    (S.filter (fun p => p%3=1 ∧ ∃ r ∈ S, ∃ t ∈ S,
      (7≤r ∧ r<t ∧ 1+p=2*(r*t) ∧ r%3=1 ∧ t%3=1 ∧
        (r%5=1 ∨ r%5=2 ∨ r%5=3) ∧ (t%5=1 ∨ t%5=2 ∨ t%5=3) ∧ (r*t)%5≠3) ∧ (d r < 1/(m:ℝ) ∨ d t < 1/(m:ℝ)))).card ≤ K

/-- Bound the forks whose odd product lies just above a power of two. The resolution may depend on the odd core. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ m : ℕ, 1 ≤ m ∧ ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
    5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
    (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
    u*(∏ p ∈ S,(1+p))=(2*b)*(∏ p ∈ S,p) →
    let d := fun q : ℕ => (Nat.clog 2 q : ℝ)-Real.logb 2 (q:ℝ)
    (S.filter (fun p => p%3=1 ∧ ∃ r ∈ S, ∃ t ∈ S,
      (7≤r ∧ r<t ∧ 1+p=2*(r*t) ∧ r%3=1 ∧ t%3=1 ∧
        (r%5=1 ∨ r%5=2 ∨ r%5=3) ∧ (t%5=1 ∨ t%5=2 ∨ t%5=3) ∧ (r*t)%5≠3) ∧ (1-2/(m:ℝ) < d r+d t ∧ d r+d t<1))).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H1_R1.H1 := by
  classical
  intro h₁ h₂ c hc cf
  obtain ⟨m₁,hm₁,A,hA⟩ := h₁ c hc cf
  obtain ⟨m₂,hm₂,B,hB⟩ := h₂ c hc cf
  let m := max m₁ m₂
  let V := ∏ q ∈ c.primeFactors, (1+q^c.factorization q)
  let w := fun k (n : ℕ) => (n.primeFactorsList.map (fun q => Nat.clog 2 (q^k))).sum
  let cap := ∑ k ∈ Finset.range (m*m+1), (k-1+w k c-w k V)
  refine ⟨cap+A+B,?_⟩
  intro a S b u ha hcard hsub hp hbal
  have pp := fun p (h : p ∈ S) => (hp p h).1
  have hV : V ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by positivity
  have bal : (2^a+1)*V*(∏p ∈ S,(1+p))=2^(a+1)*c*(∏p ∈ S,p) := by
    have seed : u=(2^a+1)*V :=
      OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times (by omega) hc
    rw [seed] at hbal
    convert hbal using 1
    dsimp [b]; ring
  have mpos : 1 ≤ m := hm₁.trans (le_max_left _ _)
  have one : 1/(m:ℝ) ≤ 1/(m₁:ℝ) := by
    apply one_div_le_one_div_of_le (by exact_mod_cast hm₁)
    exact_mod_cast (le_max_left m₁ m₂)
  have two : 2/(m:ℝ) ≤ 2/(m₂:ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hm₂) (by exact_mod_cast (le_max_right m₁ m₂))
  obtain ⟨E,_,cost,loc⟩ := localize_binary_shifts hc.pos.ne' hV mpos pp bal
  let d := fun q : ℕ => (Nat.clog 2 q : ℝ)-Real.logb 2 (q:ℝ)
  let pair := fun (p r t : ℕ) => 7≤r ∧ r<t ∧ 1+p=2*(r*t) ∧ r%3=1 ∧ t%3=1 ∧
        (r%5=1 ∨ r%5=2 ∨ r%5=3) ∧ (t%5=1 ∨ t%5=2 ∨ t%5=3) ∧ (r*t)%5≠3
  let F := S.filter fun p => p%3=1 ∧ ∃ r ∈ S, ∃ t ∈ S, pair p r t
  let U := S.filter fun p => p%3=1 ∧ ∃ r ∈ S, ∃ t ∈ S, pair p r t ∧ (d r < 1/(m₁:ℝ) ∨ d t < 1/(m₁:ℝ))
  let T := S.filter fun p => p%3=1 ∧ ∃ r ∈ S, ∃ t ∈ S, pair p r t ∧ (1-2/(m₂:ℝ) < d r+d t ∧ d r+d t<1)
  have ucap : U.card ≤ A := hA a S ha hcard hsub hp hbal
  have tcap : T.card ≤ B := hB a S ha hcard hsub hp hbal
  have cover : F ⊆ (E ∪ U) ∪ T := by
    intro p member
    obtain ⟨pS,p3,r,rs,t,ts,hpair⟩ := Finset.mem_filter.mp member
    by_cases marked : p ∈ E
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ marked)
    have fork : 1+p=2^1*(r*t) := by simpa using hpair.2.2.1
    rcases loc p pS marked r rs t ts 1 fork with lr | lt | lp
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨pS,p3,r,rs,t,ts,hpair,Or.inl (lr.trans_le one)⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨pS,p3,r,rs,t,ts,hpair,Or.inr (lt.trans_le one)⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨pS,p3,r,rs,t,ts,hpair,(sub_le_sub_left two 1).trans_lt lp.1,lp.2⟩)
  change F.card ≤ _
  have ec : E.card ≤ cap := cost
  calc
    _ ≤ ((E ∪ U) ∪ T).card := Finset.card_le_card cover
    _ ≤ (E ∪ U).card+T.card := Finset.card_union_le _ _
    _ ≤ _ := by have h := Finset.card_union_le E U; omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H1_R1_H1_R1

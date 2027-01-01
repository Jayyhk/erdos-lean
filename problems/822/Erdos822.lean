import Mathlib

namespace Erdos822

/-
# Erdős Problem 822

Does the set of integers of the form $n+\phi(n)$ have positive (lower) density?

The answer is **yes**, as Gabdullin, Iudelevich and Luca proved. `erdos_822` proves that the lower
density is positive.

Formalised by Markus Pattung in `shaivsaga/formal-conjectures-proofs`
(`bundles/PalomarShot2/PalomarShot2/Erdos822.lean`, a single module). It is reproduced here with the
`module` and `public` keywords removed. No mathematical content is changed.

Declarations that `erdos_822` does not depend on have been removed.
-/
/-! ### Upstream module `PalomarShot2/Erdos822.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
section

open _root_.Filter

open _root_.Set in
@[inline]
noncomputable abbrev _root_.Set.partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Set.Iio b).ncard / (A ∩ Set.Iio b).ncard

open _root_.Set in
noncomputable def _root_.Set.lowerDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : ℝ :=
  atTop.liminf fun (b : β) ↦ S.partialDensity A b

end
section
private lemma product_le_one {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (h : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_mul_of_nonneg_right ha hb).trans (by rw [one_mul]; exact h)
set_option exponentiation.threshold 100000
set_option maxHeartbeats 800000
open _root_.Filter _root_.Finset _root_.Real
open scoped _root_.Nat
noncomputable section
local notation "FS"=>Finset ℕ
local notation "ml"=>mul_le_mul_of_nonneg_left
local notation "mr"=>mul_le_mul_of_nonneg_right
local notation "mf"=>mem_filter.mp
local notation "ssub"=>sum_le_sum_of_subset_of_nonneg
local notation "sle"=>sum_le_sum
local notation "ndv"=>Nat.not_dvd_of_pos_of_lt
local notation "mdf"=>Finset.mem_sdiff.mp
local notation "mic"=>mem_Icc.mp
local notation "mpw"=>mem_powerset.mp
local notation "mfr"=>mem_filter.mpr
local notation "pbd"=>Nat.le_of_mem_primesLE
local notation "mple"=>Nat.mem_primesLE.mpr
local notation "dvm"=>Nat.dvd_of_mem_divisors
local notation "zp1"=>zero_le_one.trans
local notation "mnn"=>mul_nonneg
local notation "mll"=>le_of_mul_le_mul_left
local notation "mrr"=>le_of_mul_le_mul_right
local notation "ncn"=>Nat.cast_nonneg
local notation "ier"=>inter_eq_right.mpr
local notation "mce"=>Nat.ModEq.cancel_left_of_coprime
local notation "tlb"=>Nat.totient_le
local notation "dvp"=>Nat.pos_of_mem_divisors
local notation "pnn"=>prod_nonneg
local notation "ldv"=>Nat.le_of_dvd
local notation "dml"=>dvd_mul_of_dvd_left
variable {p n m x y d:ℕ} {S T:FS}
abbrev val (S:FS):=∏p∈S,p
abbrev mass (S:FS) (w:ℕ→ℝ):=∏p∈S,(1+w p)
abbrev wt (S:FS) (w:ℕ→ℝ):=∏p∈S,w p
lemma moment (S:FS) (w f:ℕ→ℝ) (hw:∀p∈S,0≤w p):∑s∈S.powerset,wt s w*∑p∈s,f p=mass S w*∑p∈S,w p/(1+w p)*f p:=by
  unfold wt mass
  induction S using Finset.induction_on with
  | empty=>simp
  | @insert p S hp ih=>
    have h:=hw p (mem_insert_self ..);have he:∀s∈S.powerset,p∉s:=fun _ hs h'=>hp (mpw hs h');rw[sum_powerset_insert hp,prod_insert hp,sum_insert hp]
    rw[sum_congr (s₁:=S.powerset) (f:=fun s=>(∏i∈insert p s,w i)*∑i∈insert p s,f i) rfl (g:=fun s=>w p*((∏i∈s,w i)*f p+(∏i∈s,w i)*∑i∈s,f i)) (fun s hs=>by rw[prod_insert (he s hs),sum_insert (he s hs)];ring)]
    rw[←mul_sum,sum_add_distrib,←sum_mul,←prod_one_add,ih (fun i hi=>hw _ (mem_insert_of_mem hi))];field_simp;ring
lemma vpos (h:∀p∈S,Nat.Prime p):0<val S:=Finset.prod_pos fun p hp=>(h p hp).pos
lemma vfac (h:∀p∈S,Nat.Prime p):(val S).primeFactors=S:=Nat.primeFactors_prod h
lemma logval (h:∀p∈S,Nat.Prime p):log (val S)=∑p∈S,log p:=by rw[val,Nat.cast_prod,Real.log_prod (fun p hp=>Nat.cast_ne_zero.mpr (h p hp).ne_zero)]
lemma floor2 (hp:0<p) (h:p≤n):n≤2*(n/p)*p:=by have e:=Nat.mod_add_div n p;have l:=Nat.mod_lt n hp;have r:p≤p*(n/p):=Nat.le_mul_of_pos_right _ (Nat.div_pos h hp);nlinarith
lemma logmass (hy:1<y) (h:S⊆Nat.primesLE y):∑p∈S,log p/p≤2*log y:=by
  have hy':0<(y:ℝ):=by exact_mod_cast (show 0<y by omega)
  apply mll _ hy';rw[Finset.mul_sum]
  calc
    _≤∑p∈(y.factorial).primeFactors,2*((y.factorial.factorization p:ℝ)*log p):=by
      refine ssub ?_ ?_ |>.trans' (sle ?_)
      · intro p hp
        obtain ⟨b,a⟩:=Nat.mem_primesLE.mp (h hp);exact Nat.mem_primeFactors.mpr ⟨a,Nat.dvd_factorial a.pos b,y.factorial_ne_zero⟩
      · exact fun p _ _=>by have:=log_natCast_nonneg p;positivity
      intro p hp;obtain ⟨b,a⟩:=Nat.mem_primesLE.mp (h hp);have g:y/p≤y.factorial.factorization p:=by rw[Nat.factorization_factorial a (Nat.lt_succ_of_lt (Nat.lt_add_one _))];simpa using single_le_sum (f:=fun i=>y/p^i) (fun _ _=>Nat.zero_le _) (show 1∈Ico 1 (Nat.log p y+1+1) by simp)
      have t:(y:ℝ)≤2*y.factorial.factorization p*p:=by exact_mod_cast (floor2 a.pos b).trans (by gcongr)
      have:0<(p:ℝ):=by exact_mod_cast a.pos
      rw[←mul_div_assoc,div_le_iff₀ this];nlinarith only[mr t (Real.log_natCast_nonneg p)]
    _≤_:=by
      have a:=Real.log_le_log (by exact_mod_cast y.factorial_pos:(0:ℝ)<y.factorial) (show (y.factorial:ℝ)≤(y:ℝ)^y by exact_mod_cast Nat.factorial_le_pow y)
      conv_lhs at a=>rw[Nat.prod_primeFactors_pow_factorization y.factorial_ne_zero,Nat.cast_prod]
      rw[Real.log_prod (fun p hp=>by have:=(Nat.prime_of_mem_primeFactors hp).pos;positivity)] at a
      simp only[Nat.cast_pow,Real.log_pow] at a;rw[←mul_sum];nlinarith
lemma step (N L p:ℕ) (hp:0<p) (hc:p.Coprime L) (f g:ℕ→ℝ) (u:ℝ) (hf:∑i∈range p,f i=p*u) (hg:∀n i,g (n+L*i)=g n) (hb:∀n,|f (n%p)*g n|≤1):∑n∈range N,f (n%p)*g n≤u*∑n∈range N,g n+2*L*(p-1:ℝ):=by
  let b n:=f (n%p)*g n;have bnd (k):|∑n∈range k,b n|≤(k:ℝ):=(abs_sum_le_sum_abs ..).trans (by simpa[b] using sum_le_sum (s:=range k) (fun n _=>hb n))
  have sh (k):∑n∈range N,b n≤(∑n∈range N,b (n+k))+2*k:=by
    have e:=sum_range_add b k N;rw[Nat.add_comm k N,sum_range_add] at e;have l:|∑n∈range k,b (N+n)|≤(k:ℝ):=(abs_sum_le_sum_abs ..).trans (by simpa[b] using sum_le_sum (s:=range k) (fun n _=>hb (N+n)))
    simp_rw[Nat.add_comm _ k];linarith[(abs_le.mp (bnd k)).2,(abs_le.mp l).1]
  have h:∀n,(∑i∈range p,b (n+L*i))=p*u*g n:=by
    intro n;simp only[b,hg,←sum_mul,←hf];congr 1;let e:=fun i=>(n+L*i)%p;have hm:Set.MapsTo e ↑(range p) ↑(range p):=fun i _=>mem_range.mpr (Nat.mod_lt _ hp);have hi:Set.InjOn e ↑(range p):=by
      intro i hi j hj hij;exact (mce hc (Nat.ModEq.add_left_cancel' n hij)).eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
    exact sum_nbij e hm hi (surjOn_of_injOn_of_card_le e hm hi le_rfl) (fun _ _=>rfl)
  apply mll _ (show (0:ℝ)<p by exact_mod_cast hp)
  have e:=sum_le_sum (s:=range p) (f:=fun _=>∑n∈range N,b n) (g:=fun i=>(∑n∈range N,b (n+L*i))+2*L*(p-1:ℝ)) (fun i hi=>(sh (L*i)).trans (by
      rw[Nat.cast_mul,←mul_assoc];exact add_le_add le_rfl (ml (by exact le_sub_iff_add_le.mpr (by exact_mod_cast mem_range.mp hi)) (by positivity))))
  rw[sum_const,sum_add_distrib,sum_comm] at e;simp_rw[h,←mul_sum,sum_const,card_range,nsmul_eq_mul] at e;unfold b at e;linarith
abbrev ind (M a n:ℕ):ℝ:=if n%M=a%M then 1 else 0
lemma avg (N M a:ℕ) (hM:0<M) (f:ℕ→ℕ→ℝ) (u:ℕ→ℝ) (h:∀p∈S,Nat.Prime p∧p.Coprime M∧u p∈Set.Icc 0 1∧(∀n,|f p n|≤1)∧∑i∈range p,f p i=p*u p):(∑n∈range N,(∏p∈S,f p (n%p))*ind M a n)≤N/(M:ℝ)*wt S u+2*M*val S:=by
  induction S using Finset.induction_on with
  | empty=>
    have e:=step N 1 M hM (Nat.coprime_one_left _).symm (fun i=>if i=a%M then 1 else 0) (fun _=>1) (M:ℝ)⁻¹ (by rw[sum_ite_eq',ite_eq_left (mem_range.mpr (Nat.mod_lt _ hM)),mul_inv_cancel₀ (by positivity)]) (by simp) (by intro n;split<;>simp)
    simp[val,wt,ind,div_eq_mul_inv] at e ⊢;linarith
  | @insert p S hp ih=>
    have h':=fun i hi=>h i (mem_insert_of_mem hi:i∈insert p S);obtain ⟨pr,cp,hu,hb,he⟩:=h p (mem_insert_self ..);let L:=M*val S
    have c:p.Coprime L:=cp.mul_right (Nat.Coprime.prod_right fun q hq=>(Nat.coprime_primes pr (h' q hq).1).mpr (by rintro rfl;contradiction))
    let g n:=(∏q∈S,f q (n%q))*ind M a n;have per (n i:ℕ):g (n+L*i)=g n:=by
      have r (q) (hq:q∣L):(n+L*i)%q=n%q:=by rw[Nat.add_mod,Nat.mod_eq_zero_of_dvd (dml hq i),add_zero,Nat.mod_mod]
      unfold g ind;rw[r M (dvd_mul_right ..)];congr 1;exact prod_congr rfl fun q hq=>by rw[r q (dvd_mul_of_dvd_right (dvd_prod_of_mem _ hq) M)]
    have bd (n):|f p (n%p)*g n|≤1:=by
      simp only[g,abs_mul,Finset.abs_prod]
      exact product_le_one (hb _) (by exact mnn (pnn fun _ _=>abs_nonneg _) (abs_nonneg _)) (product_le_one (prod_le_one₀ (fun _ _=>abs_nonneg _) fun i hi=>(h' i hi).2.2.2.1 _) (abs_nonneg _) (by unfold ind;split<;>simp))
    simp only[wt,val,prod_insert hp,mul_assoc,Nat.cast_mul];refine (step N L p pr.pos c _ _ _ he per bd).trans ?_;replace ih:=ml (ih h') hu.1;change u p*∑n∈range N,g n≤_ at ih
    simp only[L,Nat.cast_mul,val,wt] at ih ⊢;nlinarith[mr hu.2 (show 0≤(M:ℝ)*(∏q∈S,q:ℕ) by positivity)]
def exc (B:ℕ→FS) (p:ℕ):ℝ:=#(B p)/((p:ℝ)-#(B p))
def test (B:ℕ→FS) (p i:ℕ):ℝ:=if i∈B p then -1 else exc B p
def valid (B:ℕ→FS) (M p:ℕ):Prop:=p.Prime∧p.Coprime M∧5≤p∧B p⊆range p∧#(B p)≤2
lemma loc {B:ℕ→FS} (h:valid B m p):exc B p∈Set.Icc 0 1∧exc B p/(1+exc B p)≤2/p∧(∀n,|test B p n|≤1)∧∑i∈range p,test B p i=0∧∑i∈range p,test B p i*test B p i=p*exc B p:=by
  obtain ⟨_,_,a,b,c⟩:=h;have i:(5:ℝ)≤p:=by exact_mod_cast a
  have j:(#(B p):ℝ)≤2:=by exact_mod_cast c
  have l:0<(p:ℝ)-#(B p):=by linarith
  have s:(range p).filter (·∈B p)=B p:=by rw[filter_mem_eq_inter,ier b]
  have he:exc B p∈Set.Icc 0 1:=⟨div_nonneg (by positivity) l.le,(div_le_iff₀ l).mpr (by linarith)⟩
  refine ⟨he,?_,fun n=>?_,?_,?_⟩
  · have:0<(p:ℝ):=by linarith
    have:=he.1;rw[div_le_div_iff₀ (by linarith) (by linarith)]
    unfold exc;field_simp;nlinarith
  · unfold test;split
    · norm_num
    · rw[abs_of_nonneg he.1];exact he.2
  · simp only[test,sum_ite,s,←sdiff_eq_filter,card_sdiff_of_subset b,sum_const,card_range,nsmul_eq_mul,Nat.cast_sub (by omega:#(B p)≤p)]
    unfold exc;field_simp;ring
  · simp only[test,ite_mul_ite,sum_ite,s,←sdiff_eq_filter,card_sdiff_of_subset b,sum_const,card_range,nsmul_eq_mul]
    rw[Nat.cast_sub (by omega)]
    unfold exc;field_simp;ring
abbrev signal (B:ℕ→FS) (s:FS) (n:ℕ):=∏p∈s,test B p (n%p)
lemma orth (N M a:ℕ) (hM:0<M) (B:ℕ→FS) (h:∀p∈S∪T,valid B M p):(∑n∈range N,signal B S n*signal B T n*ind M a n)≤(N/(M:ℝ))*(if S=T then wt S (exc B) else 0)+2*M*(val S*val T:ℕ):=by
  let f s p i:=if p∈(s:FS) then test B p i else 1;let u p:=if p∈S∩T then exc B p else 0;have e:=avg (S:=S∪T) N M a hM (fun p i=>f S p i*f T p i) u;have v (p) (hp:p∈S∪T):=loc (h p hp);specialize e (by
    intro p hp;obtain ⟨h1,_,h3,h4,h5⟩:=v p hp;refine ⟨(h p hp).1,(h p hp).2.1,?_,?_,?_⟩
    · unfold u;split;exact h1;simp
    · intro n
      rw[abs_mul];apply product_le_one _ (abs_nonneg _)
      all_goals unfold f;split<;>simp[h3]
    · simp only[f,u,mem_inter]
      rcases mem_union.mp hp with a|a
      · by_cases b:p∈T<;>simp[a,b,h4,h5]
      · by_cases b:p∈S<;>simp[a,b,h4,h5])
  have vf (s) (hs:s⊆S∪T) (n):∏p∈S∪T,f s p (n%p)=signal B s n:=by simp only[f,←prod_filter,filter_mem_eq_inter,ier hs,signal]
  have vu:wt (S∪T) u=if S=T then wt S (exc B) else 0:=by
    split
    · subst T;simp only[wt,union_idempotent,u,inter_self];exact prod_congr rfl fun _ hp=>ite_eq_left hp
    next hn=>
      obtain ⟨p,hp⟩:=not_forall.mp (mt Finset.ext hn);unfold wt;exact prod_eq_zero (i:=p) (by simp only[mem_union];tauto) (ite_eq_right (by simp only[mem_inter];tauto))
  simp_rw[prod_mul_distrib,vf S subset_union_left,vf T subset_union_right,vu] at e;refine e.trans ?_;gcongr
  exact ldv (Nat.mul_pos (vpos (fun i hi=>(h i (mem_union_left _ hi)).1)) (vpos (fun i hi=>(h i (mem_union_right _ hi)).1))) ⟨val (S∩T),(prod_union_inter ..).symm⟩
abbrev cut (S:FS) (y:ℕ):={s∈S.powerset | val s≤y^8}
lemma kept (hy:1<y) (h:S⊆y.primesLE) (w:ℕ→ℝ) (hw:∀p∈S,0≤w p) (hr:∀p∈S,w p/(1+w p)≤2/p):mass S w≤2*∑s∈cut S y,wt s w:=by
  have hp:0<log y:=Real.log_pos (by exact_mod_cast hy)
  have e:=moment S w (fun p=>log p) hw;have l:∑p∈S,w p/(1+w p)*log p≤4*log y:=by
    refine (sum_le_sum (s:=S) (g:=fun p:ℕ=>2*(log p/p)) fun p h'=>?_).trans ?_
    · convert (mr (hr p h') (log_natCast_nonneg p)) using 1;ring
    rw[←mul_sum];linarith[logmass hy h]
  have g:0≤ mass S w:=pnn fun i hi=>by have:=hw i hi;positivity
  have t:∀s∈S.powerset,wt s w*(8*log y)≤wt s w*(∑p∈s,log p)+(if val s≤y^8 then wt s w else 0)*(8*log y):=by
    intro s hs;have v:0≤wt s w:=pnn fun i hi=>hw i (mpw hs hi);split
    · exact le_add_of_nonneg_left (mnn v (sum_nonneg fun p _=>log_natCast_nonneg p))
    next a=>
      rw[zero_mul,add_zero,←logval (fun _ hi=>Nat.prime_of_mem_primesLE (h (mpw hs hi)))];apply ml _ v
      simpa using Real.log_le_log (by positivity:0<(y:ℝ)^8) (by exact_mod_cast (lt_of_not_ge a).le:(y:ℝ)^8≤val s)
  have b:=sle t;rw[←sum_mul,sum_add_distrib,e,←sum_mul,←sum_filter] at b;change (∑s∈S.powerset,∏i∈s,w i)*_≤_ at b;rw[←prod_one_add] at b;apply mrr _ hp;unfold cut mass at *
  nlinarith only[b,ml l g]
lemma sieve {A:FS} {M a N:ℕ} {B:ℕ→FS} (hy:1<y) (hs:S⊆y.primesLE) (hv:∀p∈S,valid B M p) (hm:0<M) (hn:M^2*y^32≤N) (ha:∀n∈A,n<N∧n≡a [MOD M]∧∀p∈S,n%p∉B p):(#A:ℝ)*M*mass S (exc B)≤6*N:=by
  let K:=cut S y;let J:=∑s∈K,wt s (exc B);have h (s) (h:s∈K):=mpw (mf h).1;have vp (s) (h':s∈K):=fun i hi=>(hv i (h s h' hi)).1;have cardK:#K≤y^8:=by
    have c:=card_le_card_of_injOn (s:=K) (t:=Icc 1 (y^8)) val (fun s hs=>mem_Icc.mpr ⟨vpos (vp s hs),(mf hs).2⟩) (fun s hs t ht e=>by rw[←vfac (vp s hs),←vfac (vp t ht),e])
    simpa using c
  have j:1≤J:=by
    have hj:=single_le_sum (s:=K) (f:=fun s=>wt s (exc B)) (fun s h'=>pnn fun i hi=>(loc (hv i (h s h' hi))).1.1) (show ∅∈K by simp[K,cut,val,Nat.one_le_pow 8 y (by omega)])
    simpa[wt] using hj
  let F n:=(∑s∈K,signal B s n)^2*ind M a n;have lb:(#A:ℝ)*J^2≤∑n∈range N,F n:=by
    rw[←nsmul_eq_mul,←sum_const];refine (sle ?_).trans (ssub (fun n hn'=>mem_range.mpr (ha n hn').1) (fun _ _ _=>by unfold F ind;split<;>positivity))
    intro n hn';obtain ⟨_,eq,avoid⟩:=ha n hn';have q:(∑s∈K,signal B s n)=J:=sum_congr rfl fun s h'=>prod_congr rfl fun i hi=>ite_eq_right (avoid i (h s h' hi));simp[F,q,ind,show n%M=a%M from eq]
  have ub:∑n∈range N,F n≤N/(M:ℝ)*J+(#K:ℝ)*(#K*(2*M*(y^8*y^8:ℕ):ℝ)):=by
    simp only[F,sq,sum_mul,mul_sum];rw[sum_comm];have o (s) (hs':s∈K) (t) (ht:t∈K):(∑n∈range N,signal B s n*signal B t n*ind M a n)≤(N/(M:ℝ))*(if s=t then wt s (exc B) else 0)+2*M*(y^8*y^8:ℕ):=by
      refine (orth N M a hm B (fun i hi=>hv i (union_subset (h s hs') (h t ht) hi))).trans ?_;have:=(mf hs').2;have:=(mf ht).2;gcongr
    have b:=sle fun s hs'=>sle (o s hs');rw[sum_comm] at b;refine le_trans (le_of_eq (sum_congr rfl fun s _=>sum_comm)) (b.trans ?_);apply le_of_eq
    simp only[sum_add_distrib,←mul_sum,sum_ite_eq,sum_const,nsmul_eq_mul,←sum_filter,filter_mem_eq_inter,inter_self,J];ring
  have z:0<(M:ℝ):=by positivity
  have er:(#K:ℝ)*(#K*(2*M*(y^8*y^8:ℕ):ℝ))*M≤2*N:=by
    have k:(#K:ℝ)≤(y:ℝ)^8:=by exact_mod_cast cardK
    push_cast
    calc
      _≤(y:ℝ)^8*(y^8*(2*M*(y^8*y^8)))*M:=by gcongr
      _=2*((M:ℝ)^2*y^32):=by ring
      _≤_:=by gcongr;exact_mod_cast hn
  have ij:(#A:ℝ)*M*J≤3*N:=by
    have b:=mr (lb.trans ub) z.le;rw[add_mul,mul_right_comm ((N:ℝ)/M),div_mul_cancel₀ _ z.ne'] at b;apply mrr _ (show 0<J by linarith)
    nlinarith only[b,er,ml j (Nat.cast_nonneg (α:=ℝ) N)]
  have l:=kept hy hs (exc B) (fun i hi=>(loc (hv i hi)).1.1) fun i hi=>(loc (hv i hi)).2.1;refine (ml l (by positivity:0≤(#A:ℝ)*M)).trans ?_
  change _*(2*J)≤_;linarith
abbrev e (p:ℕ):ℝ:=((p:ℝ)-1)⁻¹
abbrev Z (P:FS):=mass P e
lemma ep (hp:p.Prime):0<e p:=inv_pos.mpr (sub_pos.mpr (by exact_mod_cast hp.one_lt))
lemma e1 (hp:p.Prime):(p:ℝ)*e p=1+e p:=by
  have h:(1:ℝ)<p:=by exact_mod_cast hp.one_lt
  have t:=mul_inv_cancel₀ (sub_pos.mpr h).ne';unfold e;linarith
def localK (m k p:ℕ):ℝ:=if p∣φ m∧p∣φ k then if p∣m then (if p∣k then p else 0) else (if p∣k then 0 else 1+e p) else 1
abbrev kernel (P:FS) (m k:ℕ):=wt P (localK m k)
lemma kpos (h:∀p∈S,Nat.Prime p) (m k:ℕ):0≤kernel S m k:=by exact pnn fun i hi=>by have:=ep (h i hi);unfold localK;split_ifs<;>positivity
lemma averageK (h:∀p∈S,Nat.Prime p) (m:ℕ):∑s∈S.powerset,wt s e*kernel S m (val s)=Z S:=by
  induction S using Finset.induction_on_min with
  | empty=>simp[kernel,wt,Z,mass]
  | insert p S hS ih=>
    have hp:p∉S:=fun l=>lt_irrefl _ (hS p l);have r:=h p (mem_insert_self ..);have u:=fun i hi=>h i (mem_insert_of_mem hi:i∈insert p S);rw[sum_powerset_insert hp,←sum_add_distrib];change _=∏i∈insert p S,(1+e i);rw[prod_insert hp]
    change _=_*Z S;rw[←ih u,mul_sum];refine sum_congr rfl fun s hs=>?_;have sub:=mpw hs;have ps:p∉s:=fun l=>hp (sub l)
    have c:p.Coprime (val s):=Nat.Coprime.prod_right fun i hi=>(Nat.coprime_primes r (u i (sub hi))).mpr (hS i (sub hi)).ne;have nd:¬p∣val s:=r.coprime_iff_not_dvd.mp c;have k:kernel S m (p*val s)=kernel S m (val s):=by
      refine prod_congr rfl fun q hq=>?_;have a:=hS q hq;have b:=u q hq;have d:=ndv (by have:=r.two_le;omega:0<p-1) (by omega:p-1<q)
      simp[localK,Nat.totient_mul c,Nat.totient_prime r,b.dvd_mul,d,ndv r.pos a]
    have d:=ndv (by have:=r.two_le;omega:0<p-1) (by have:=r.pos;omega:p-1<p)
    have g:localK m (val s) p+e p*localK m (p*val s) p=1+e p:=by simp only[localK,Nat.totient_mul c,Nat.totient_prime r,r.dvd_mul,nd,d,dvd_refl,false_or,true_or,ite_false,ite_true];split_ifs<;>simp[mul_comm (e p),e1 r]
    have ne a:kernel (insert p S) m a=localK m a p*kernel S m a:=prod_insert hp;rw[show val (insert p s)=p*val s from prod_insert ps,ne,ne,k,show wt (insert p s) e=e p*wt s e from prod_insert ps,←g];ring
abbrev R (n:ℕ):ℝ:=(n:ℝ)⁻¹
abbrev H (s:FS):=∑i∈s,R i
abbrev P (n:ℕ):=n.primesLE
abbrev z (n:ℕ):=Z n.primeFactors
abbrev Ps (S:FS):=∀p∈S,Nat.Prime p
lemma pf (x:ℕ):Ps x.primeFactors:=fun _ h=>Nat.prime_of_mem_primeFactors h
lemma pl (x:ℕ):Ps (P x):=fun _ h=>Nat.prime_of_mem_primesLE h
lemma e2 (h:p.Prime):e p≤1:=by exact inv_le_one_of_one_le₀ (by rw[le_sub_iff_add_le];norm_num;exact_mod_cast h.two_le)
lemma z1 (h:Ps S):1≤Z S:=one_le_prod₀ (fun i hi=>by have:=ep (h i hi);linarith)
lemma zm (h:S⊆T) (ht:Ps T):Z S≤Z T:=prod_le_prod_of_subset_of_one_le₀ h (fun i hi=>by have:=ep (ht i (h hi));positivity) fun i hi _=>by have:=ep (ht i hi);linarith
lemma zu (hs:Ps S) (ht:Ps T):Z (S∪T)≤Z S*Z T:=by have hu:Ps (S∪T):=fun i hi=>(mem_union.mp hi).elim (hs i) (ht i);exact (le_mul_of_one_le_right (zp1 (z1 hu)) (z1 (S:=S∩T) (fun i hi=>hs _ (mem_inter.mp hi).1))).trans_eq (prod_union_inter ..)
lemma zz (a b:ℕ):z (a*b)≤z a*z b:=by
  by_cases h:a=0∨b=0
  · rcases h with rfl|rfl<;>simpa[z,Z,wt,mass] using (z1 (pf _))
  rw[z,Nat.primeFactors_mul (not_or.mp h).1 (not_or.mp h).2];exact zu (pf _) (pf _)
lemma zsub (h:d∣n) (hn:n≠0):z d≤z n:=zm (Nat.primeFactors_mono h hn) (pf _)
lemma euler (s:ℝ) (hs:0<s) (h:Ps S) (H:∀i∈T,i∈Nat.factoredNumbers S):∑i∈T,(i:ℝ)^(-s)≤∏i∈S,(1-(i:ℝ)^(-s))⁻¹:=by
  let f:ℕ→*ℝ:=⟨⟨fun i=>(i:ℝ)^(-s),by simp⟩,by intros;simp[Real.mul_rpow]⟩
  have a:=(EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric (f:=f) (fun {p} hp=>by
      change ‖(p:ℝ)^(-s)‖<1;rw[Real.norm_of_nonneg (by positivity)]
      exact rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)) S).2
  rw[filter_true_of_mem h] at a;let b:T→Nat.factoredNumbers S:=fun i=>⟨i,H _ i.2⟩;have c:Function.Injective b:=fun i j e=>Subtype.ext (congrArg (fun z:Nat.factoredNumbers S=>z.val) e)
  have l:=sum_le_hasSum (univ.image b) (fun x _=>show 0≤(x.val:ℝ)^(-s) by positivity) a
  rw[sum_image c.injOn] at l;rw[←Finset.sum_coe_sort];exact l
lemma logZ (y:ℕ):log y≤Z (P y):=by
  have a:=euler 1 one_pos (pl y) (T:=Icc 1 y) (by
    intro n hn;obtain ⟨l,r⟩:=mic hn;exact Nat.mem_factoredNumbers'.mpr fun p hp hd=>mple ⟨(ldv l hd).trans r,hp⟩)
  simp only[rpow_neg_one] at a;refine (by simpa[harmonic_eq_sum_Icc] using log_le_harmonic_floor y (ncn y):log y≤∑i∈Icc 1 y,(i:ℝ)⁻¹).trans (a.trans_eq ?_)
  refine prod_congr rfl fun p hp=>?_;have t:(1:ℝ)<p:=by exact_mod_cast (pl y p hp).one_lt
  have u:0<(1:ℝ)-(p:ℝ)⁻¹:=sub_pos.mpr (inv_lt_one_of_one_lt₀ t);rw[←e1 (pl y p hp)];unfold e;field_simp
lemma zle (hy:0<y):Z (P y)≤y:=by
  induction y,hy using Nat.le_induction with
  | base=>simp[P,Z,mass,Nat.primesLE]
  | succ n hn ih=>
    rw[P,Nat.primesLE_succ];split
    next h=>
      unfold Z mass;rw[prod_insert (Nat.notMem_primesLE _)];have t:0<(n:ℝ):=by exact_mod_cast hn
      refine (ml ih (by have:=ep h;positivity)).trans ?_
      simp[e,add_mul,t.ne',add_comm]
    · push_cast;exact ih.trans (by linarith)
lemma negres (hp:p.Prime) (a:ℕ):p∣n+a↔n%p=((-(a:ZMod p)).val):=by have:NeZero p:=⟨hp.ne_zero⟩;rw[←Nat.modEq_zero_iff_dvd,←ZMod.natCast_eq_natCast_iff,Nat.cast_add,Nat.cast_zero,←eq_neg_iff_add_eq_zero,←ZMod.val_natCast,(ZMod.val_injective p).eq_iff]
abbrev sig (y a b:ℕ):={p∈P y | a≡b [MOD p]}
lemma sift {A:FS} {M D a b N:ℕ} (hy:1<y) (hm:0<M) (hn:M^2*y^32≤N) (hd:M∣D) (hD:D≠0) (ha:∀n∈A,n<N∧∀p∈P y,p∣n+a∨p∣n+b→p∣D) (hc:∀n∈A,∀k∈A,n≡k [MOD M]):(#A:ℝ)*M*Z (P y)^2≤6*N*(z D*Z (P 4))^2*Z (sig y a b):=by
  let L:=D.primeFactors∪P 4;let S:=P y \ L;let B (p:ℕ):FS:={(-(a:ZMod p)).val,(-(b:ZMod p)).val};have ps:Ps S:=fun i hi=>pl y i (mdf hi).1;have hl:Ps L:=fun i hi=>(mem_union.mp hi).elim (pf _ i) (pl _ i)
  have v (p) (hp:p∈S):valid B M p:=by
    have t:=ps p hp;have:NeZero p:=⟨t.ne_zero⟩;have h:=mdf hp
    refine ⟨t,t.coprime_iff_not_dvd.mpr (fun d=>h.2 (mem_union_left _ (t.mem_primeFactors (d.trans hd) hD))),by by_contra! l;exact h.2 (mem_union_right _ (mple ⟨by omega,t⟩)),?_,?_⟩
    · simp[B,insert_subset_iff,ZMod.val_lt]
    · exact (card_insert_le ..).trans (by simp)
  have zt:Z (P y)≤Z S*(z D*Z (P 4)):=(zm (show P y⊆S∪L by unfold S;grind) (fun i hi=>(mem_union.mp hi).elim (ps i) (hl i))).trans ((zu ps hl).trans (ml (zu (pf _) (pl _)) (zp1 (z1 ps))))
  have bnd:Z S^2≤ mass S (exc B)*Z (sig y a b):=by
    let w p:=if a≡b [MOD p] then 1+e p else 1;have hw:wt S w=Z (S.filter (fun p=>a≡b [MOD p])):=by simp[wt,w,←prod_filter,Z,mass]
    refine le_trans ?_ (ml (hw.le.trans (zm (filter_subset_filter _ sdiff_subset) (fun i hi=>pl _ _ (mf hi).1))) (pnn fun p hp=>by have:=(loc (v p hp)).1.1;positivity))
    unfold Z mass wt;rw[←prod_pow,←prod_mul_distrib];refine prod_le_prod₀ (fun _ _=>sq_nonneg _) fun p hp=>?_;have t:(5:ℝ)≤p:=by exact_mod_cast (v p hp).2.2.1
    have:NeZero p:=⟨(ps p hp).ne_zero⟩;have he:(-(a:ZMod p)).val=(-(b:ZMod p)).val↔a≡b [MOD p]:=by rw[(ZMod.val_injective p).eq_iff,neg_inj,ZMod.natCast_eq_natCast_iff]
    by_cases h:a≡b [MOD p]
    · simp[w,h,B,exc,he.mpr h,e];field_simp;exact le_rfl
    · simp[w,h,exc,B,card_insert_of_notMem,mt he.mp h,e]
      have h1:0<(p:ℝ)-1:=by linarith
      have h2:0<(p:ℝ)-2:=by linarith
      field_simp;nlinarith
  have pp:=zp1 (z1 (pl y));have gg:=zp1 (z1 (S:=sig y a b) (fun i hi=>pl y i (mf hi).1));obtain h|⟨k,hk⟩:=A.eq_empty_or_nonempty
  · rw[h,card_empty,Nat.cast_zero,zero_mul,zero_mul];positivity
  have c:=sieve (S:=S) (B:=B) hy sdiff_subset v hm hn (a:=k) (A:=A) (by
    intro n hn;refine ⟨(ha _ hn).1,hc n hn k hk,fun i hi h=>(mdf hi).2 (mem_union_left _ ((ps i hi).mem_primeFactors ((ha _ hn).2 i (mdf hi).1 ?_) hD))⟩;simpa[B,negres (ps i hi)] using h)
  refine (ml (pow_le_pow_left₀ pp zt 2) (by positivity:0≤(#A:ℝ)*M)).trans ?_
  rw[mul_pow]
  calc
    _≤(#A:ℝ)*M*(mass S (exc B)*Z (sig y a b)*(z D*Z (P 4))^2):=by gcongr
    _≤_:=by linarith only[mr c (mnn gg (sq_nonneg (z D*Z (P 4))))]
abbrev J (x:ℕ):=Icc 1 x
abbrev Q (y a:ℕ):=P (y^(4*a)) \ P (y^a)
lemma memQ {a:ℕ}:p∈Q y a↔p.Prime∧y^a<p∧p≤y^(4*a):=by
  constructor
  · intro h
    obtain ⟨r,s⟩:=Finset.mem_sdiff.mp h;obtain ⟨t,b⟩:=Nat.mem_primesLE.mp r;exact ⟨b,lt_of_not_ge (fun h=>s (mple ⟨h,b⟩)),t⟩
  · rintro ⟨r,s,t⟩
    exact mem_sdiff.mpr ⟨mple ⟨t,r⟩,fun h=>s.not_ge (pbd h)⟩
lemma Hlb (n:ℕ):log n≤H (J n):=by simpa[H,R,J,harmonic_eq_sum_Icc] using log_le_harmonic_floor n (ncn n)
lemma Hub (n):H (J n)≤1+log n:=by simpa[H,R,J,harmonic_eq_sum_Icc] using harmonic_le_one_add_log n
lemma Hl (y a:ℕ) (h:1≤log y):H (J (y^a))≤(a+1:ℝ)*log y:=by refine (Hub _).trans ?_;rw[Nat.cast_pow,log_pow];linarith
lemma pp (y:ℕ) (hy:1<y) (a b:ℕ) (h:a≤b):y^a≤y^b:=Nat.pow_le_pow_right (by omega) h
lemma lp {a:ℕ} (hy:1<y) (h:1≤a):y≤y^a:=by simpa using pp y hy 1 a h
lemma ld {a b i:ℕ} (_hy:1<y) (hi:i∈J (y^b)) (h:b≤a):y^(a-b)≤y^a/i:=by rw[Nat.le_div_iff_mul_le (mic hi).1];exact (Nat.mul_le_mul_left _ (mic hi).2).trans_eq (by rw[←pow_add,Nat.sub_add_cancel h])
lemma cp {a b i:ℕ} (hy:16≤y) (h:b+4≤a) (hb:a≤y) (hi:i∈J (y^(a-(b+4)))):(y^a:ℕ)*R i≤8*(a:ℝ)*log y*#(P (y^a/i) \ P (y^b)):=by
  have py:1<y:=by omega
  have ly:=log_natCast_nonneg y;have ly':=log_le_sub_one_of_pos (by positivity:(0:ℝ)<y)
  let t:=y^a/i;have tu:y^(b+4)≤t:=(pp y py _ _ (by omega)).trans (ld py hi (by omega))
  have tp:0<t:=lt_of_lt_of_le (by positivity) tu
  have t1:t≤y^a:=Nat.div_le_self ..;have i0:0< i:=(mic hi).1;have f:(y^a:ℕ)*R i≤2*(t:ℝ):=by
    rw[R,←div_eq_mul_inv,div_le_iff₀ (by positivity)]
    exact_mod_cast floor2 i0 (Nat.le_of_not_gt fun g=>tp.ne' (Nat.div_eq_of_lt g))
  have low:(t:ℝ)*log 2-log (t+1:ℝ)≤#(P t)*log t:=by rw[P,Nat.primesLE_card_eq_primeCounting];exact (Chebyshev.psi_ge t).trans (Chebyshev.psi_le_primeCounting_mul_log _)
  have a1:log (t+1:ℝ)≤log t+log 2:=by
    rw[←log_mul (by positivity) (by norm_num)]
    have:(1:ℝ)≤t:=by exact_mod_cast tp
    exact log_le_log (by positivity) (by linarith)
  have a2:log t≤(a:ℝ)*log y:=by simpa[log_pow] using log_le_log (Nat.cast_pos.mpr tp) (Nat.cast_le.mpr t1)
  have e:#(P t)≤#(P t \ P (y^b))+y^b:=by
    have z:#(P (y^b))≤y^b:=by simpa[J] using card_le_card (show P (y^b)⊆J (y^b) from fun _ hh=>mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hh).one_le,pbd hh⟩)
    exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_left z _)
  have b1:1≤(y:ℝ)^b:=one_le_pow₀ (by exact_mod_cast py.le)
  have b2:(16:ℝ)*(y:ℝ)^b*y^2≤t:=by
    have g:(16:ℝ)≤(y:ℝ)^2:=by exact_mod_cast hy.trans (lp py (by decide:1≤2))
    calc
      _≤(y:ℝ)^2*y^b*y^2:=by gcongr
      _=(y:ℝ)^(b+4):=by rw[pow_add];ring
      _≤_:=by exact_mod_cast tu
  have u:(1:ℝ)≤y^2:=one_le_pow₀ (by exact_mod_cast py.le)
  have v:(a:ℝ)*log y≤(y:ℝ)^2:=by rw[sq];gcongr;linarith
  have w:(#(P t):ℝ)*log t≤(#(P t \ P (y^b)):ℝ)*(a*log y)+y^b*(y:ℝ)^2:=by
    rw[←Nat.cast_pow (α:=ℝ) y b]
    calc
      _≤(#(P t \ P (y^b))+(y^b:ℕ):ℝ)*(a*log y):=by gcongr;exact_mod_cast e
      _≤_:=by rw[add_mul];gcongr
  change _≤(8*(a:ℝ)*log y)*(#(P t \ P (y^b)):ℝ)
  nlinarith only[f,low,a1,a2,b2,w,v,u,one_le_mul_of_one_le_of_one_le b1 u,le_mul_of_one_le_left (by positivity:0≤(y:ℝ)^2) b1,ml log_two_gt_d9.le (by positivity:(0:ℝ)≤t),log_two_lt_d9]
lemma rectangles (x k:ℕ) (A:FS) (h:∀p∈A,0<p):∑i∈J k,(#{p∈A | p≤x/i}:ℝ)=∑p∈A,(↑(min k (x/p)):ℝ):=by
  simp only[←sum_boole];rw[sum_comm];refine sum_congr rfl fun p hp=>?_;rw[sum_boole];have e:{i∈J k | p≤x/i}=J (min k (x/p)):=by ext i;simp only[J,mem_filter,mem_Icc,le_min_iff,and_assoc];exact and_congr_right fun i0=>and_congr_right fun _=>by rw[Nat.le_div_iff_mul_le i0,Nat.le_div_iff_mul_le (h p hp),mul_comm]
  simp[e,J]
lemma primeH {a:ℕ} (h:16≤a) (hy:4*a≤y):1/32≤H (Q y a):=by
  have yp:16≤y:=by omega
  have u:(0:ℝ)<(y^(4*a):ℕ):=by positivity
  have v:0<log y:=log_pos (by exact_mod_cast (show 1<y by omega))
  have w:0<(a:ℝ):=by positivity
  have z (p) (hp:p∈Q y a):=(memQ.mp hp).1.pos;have e:=sum_le_sum (s:=J (y^a)) (fun i hi=>cp yp (a:=4*a) (b:=a) (i:=i) (by omega) hy (mem_Icc.mpr ⟨(mic hi).1,(mic hi).2.trans (pp y (by omega) _ _ (by omega))⟩))
  have d:∑i∈J (y^a),(#(P (y^(4*a)/i) \ P (y^a)):ℝ)≤(y^(4*a):ℕ)*H (Q y a):=by
    refine (sum_le_sum (g:=fun i:ℕ=>(#{p∈Q y a | p≤y^(4*a)/i}:ℝ)) ?_).trans ?_
    · intro i hi;norm_cast;apply card_le_card
      exact fun p hp=>mfr ⟨mem_sdiff.mpr ⟨Nat.primesLE_mono (Nat.div_le_self ..) (mdf hp).1,(mdf hp).2⟩,pbd (mdf hp).1⟩
    rw[rectangles _ _ _ z,H,mul_sum];exact sle fun p _=>by rw[R,←div_eq_mul_inv];exact (Nat.cast_le.mpr (min_le_right _ _)).trans Nat.cast_div_le
  rw[←mul_sum,←mul_sum] at e;have b:=Hlb (y^a);rw[Nat.cast_pow,log_pow] at b;have C:=(ml b u.le).trans (e.trans (ml d (by positivity)))
  push_cast at C;apply mll _ (show 0<((y:ℝ)^(4*a))*a*log y by positivity)
  linarith
lemma ze:Z (P 4)≤4:=by simpa using zle (by decide:0<4)
lemma primeAP {a:ℕ} (hy:1<y) (ly:1≤log y) (ha:1≤a) (hd:0<d) (hs:S⊆Q y a) (hm:d^2*y^32≤y^a) (hc:∀p∈S,∀q∈S,p≡q [MOD d]):H S*d≤400*(3*a+1:ℝ)*(z d)^2:=by
  have hl:0<log y:=by linarith
  have hz:0<Z (P y):=hl.trans_le (logZ _);let x:=y^(4*a);have px:0<(x:ℝ):=by unfold x;positivity
  have u (p) (hp:p∈S):=memQ.mp (hs hp);have h (i) (hi:i∈J (y^(3*a))):(#{p∈S | p≤x/i}:ℝ)*d*log y≤192*x*z d^2*R i:=by
    have il:=(mic hi).1;have it:y^a≤x/i:=(pp y hy a (4*a-3*a) (by omega)).trans (ld hy hi (by omega))
    have tp:1≤x/i:=(hy.le.trans (lp hy ha)).trans it
    have h':=sift (A:={p∈S | p≤x/i}) (a:=0) (b:=0) hy hd ((hm.trans it).trans (Nat.le_succ _)) (dvd_refl d) hd.ne' (fun p hp=>⟨Nat.lt_succ_of_le (mf hp).2,fun l h' hh=>by
        have g:=u p (mf hp).1;have l1:=pbd h';have l2:=(lp hy ha).trans_lt g.2.1;have e:=(g.1.dvd_iff_eq (pl _ _ h').ne_one).mp (by simpa using hh)
        omega⟩) (fun p hp q hq=>hc _ (mf hp).1 _ (mf hq).1)
    rw[show sig y 0 0=P y by ext;simp[sig,Nat.ModEq],sq (Z (P y)),←mul_assoc,mul_le_mul_iff_left₀ hz] at h'
    have h1:(↑(x/i+1):ℝ)≤2*x*R i:=by
      have:(1:ℝ)≤↑(x/i):=by exact_mod_cast tp
      rw[R,mul_assoc,←div_eq_mul_inv];push_cast;linarith[(Nat.cast_div_le (m:=x) (n:=i) (α:=ℝ))]
    refine (ml (logZ y) (by positivity:(0:ℝ)≤_)).trans (h'.trans ?_)
    have e:0<z d:=zero_lt_one.trans_le (z1 (pf _));have hzp:=zero_lt_one.trans_le (z1 (pl 4))
    calc
      _≤6*(2*x*R i)*(z d*4)^2:=by gcongr;exact ze
      _=_:=by ring
  have r:=sle h;rw[←sum_mul,←sum_mul,rectangles _ _ _ (fun p hp=>(u p hp).1.pos),←mul_sum] at r;have s:(x:ℝ)*H S≤2*(∑p∈S,(↑(min (y^(3*a)) (x/p)):ℝ)):=by
    rw[H,mul_sum,mul_sum];refine sle fun p hp=>?_;have g:=u p hp;have t:x/p≤y^(3*a):=by
      have e:y^(3*a)*y^a=x:=by rw[←pow_add,show 3*a+a=4*a by omega]
      exact Nat.div_le_of_le_mul (by rw[←e,Nat.mul_comm p];gcongr;exact g.2.1.le)
    rw[min_eq_right t,R,←div_eq_mul_inv,div_le_iff₀ (by exact_mod_cast g.1.pos)]
    exact_mod_cast floor2 g.1.pos g.2.2
  apply mll _ (mul_pos px hl);have b:=ml (Hl y (3*a) ly) (by positivity:(0:ℝ)≤192*x*z d^2)
  push_cast at b;nlinarith only[mr s (by positivity:(0:ℝ)≤d*log y),r,b,show 0≤(x:ℝ)*log y*(3*a+1)*z d^2 by positivity]
lemma unionLB (F:ℕ→FS) (K:ℝ) (hk:1≤K) (h:∀m∈S,∑n∈S with m<n,(#(F m∩F n):ℝ)≤K*#(F m)):∑m∈S,(#(F m):ℝ)≤(1+2*K)*#(S.biUnion F):=by
  classical
  let U:=S.biUnion F;let r i x:=if x∈F i then (1:ℝ) else 0;let L:=∑i∈S,(#(F i):ℝ);have u i (hi:i∈S):F i⊆U:=subset_biUnion_of_mem F hi;have a:(∑x∈U,∑i∈S,r i x)=L:=by rw[sum_comm];exact sum_congr rfl fun i hi=>by simp[r,ier (u i hi)]
  let b i j:=(#(F i∩F j):ℝ);let c i j:=if i<j then b i j else 0;have e:(∑x∈U,(∑i∈S,r i x)^2)=∑i∈S,∑j∈S,b i j:=by
    simp only[sq,sum_mul,mul_sum];rw[sum_comm];refine sum_congr rfl fun i hi=>?_;rw[sum_comm];refine sum_congr rfl fun j _=>?_;have t:(F j∩F i)⊆U:=inter_subset_right.trans (u i hi)
    have w x:r j x*r i x=if x∈F j∩F i then 1 else 0:=by by_cases a:x∈F j<;>by_cases d:x∈F i<;>simp[r,a,d]
    simp_rw[w];rw[sum_boole,filter_mem_eq_inter,ier t,inter_comm]
  have d:∑i∈S,∑j∈S,b i j≤(1+2*K)*L:=by
    have f i j:b i j=(if i=j then (#(F i):ℝ) else 0)+c i j+c j i:=by
      rcases lt_trichotomy i j with h|rfl|h
      · simp[c,h,h.ne,h.not_gt]
      · simp[c,b]
      · simp[c,h,h.ne',h.not_gt,b,inter_comm]
    have l:∑i∈S,∑j∈S,c i j≤K*L:=by unfold L c;rw[mul_sum];simp_rw[←sum_filter];exact sle h
    simp only[f,sum_add_distrib,sum_ite_eq,←sum_filter,filter_mem_eq_inter,inter_self];rw[show (∑i∈S,∑j∈S,c j i)=∑j∈S,∑i∈S,c j i from sum_comm];unfold L at *;linarith
  have z:=sq_sum_le_card_mul_sum_sq (s:=U) (f:=fun x=>∑i∈S,r i x);rw[a,e] at z;have pos:0≤L:=sum_nonneg fun _ _=>ncn _;rcases pos.eq_or_lt with g|g
  · change L≤_;rw[←g];positivity
  apply mrr _ g;change L*L≤_*L;linarith only[z,ml d (Nat.cast_nonneg (α:=ℝ) #U)]
abbrev A (m:ℕ):=m+φ m
abbrev X (y:ℕ):=y^100000
abbrev F (y m:ℕ):=(P (X y/m) \ P (y^21000)).image (fun p=>A (m*p))
lemma lin (hm:0< m) (hp:p.Prime) (h:m<p):A (m*p)+φ m=A m*p:=by
  rw[A,A,Nat.totient_mul (hp.coprime_iff_not_dvd.mpr (ndv hm h)).symm,Nat.totient_prime hp];have e:p-1+1=p:=by have:=hp.pos;omega
  nlinarith[congrArg (φ m*·) e]
lemma Fmem (hy:1<y) (hm:m∈J (y^21000)) (h:n∈F y m):n<4*X y∧n≡m [MOD A m]∧∀p∈P y,(p∣n+φ m→p∣A m)∧(p∣φ m→(p∣n↔p∣m)):=by
  obtain ⟨l,r⟩:=mic hm;obtain ⟨q,hq,rfl⟩:=mem_image.mp h;obtain ⟨u,v⟩:=mdf hq;obtain ⟨a,b⟩:=Nat.mem_primesLE.mp u;have t:y^21000<q:=by_contra fun c=>v (mple ⟨le_of_not_gt c,b⟩)
  have eq:=lin l b (r.trans_lt t);have am:A m∣A (m*q)+φ m:=eq.symm ▸ dvd_mul_right _ q;refine ⟨?_,Nat.ModEq.add_right_cancel' (φ m) (am.modEq_zero_nat.trans (dvd_refl (A m)).zero_modEq_nat),?_⟩
  · have w:=(Nat.le_div_iff_mul_le l).mp a
    have:0<X y:=by unfold X;positivity
    unfold A;nlinarith[tlb (m*q)]
  intro p hp;have pr:=pl _ _ hp;have z:¬p∣q:=fun hd=>((pbd hp).trans_lt ((lp hy (by decide:1≤21000)).trans_lt t)).ne ((b.dvd_iff_eq pr.ne_one).mp hd).symm
  rw[eq,pr.dvd_mul,or_iff_left z];refine ⟨id,fun w=>?_⟩;have e:p∣A (m*q)+φ m↔p∣A m:=by rw[eq,pr.dvd_mul,or_iff_left z]
  simpa[A,Nat.dvd_add_left w] using e
abbrev G (m n:ℕ):=Nat.gcd (A m) (A n)
def fits (y m n:ℕ):=m<n∧m≡n [MOD G m n]∧∀p∈P y,p∣φ m→p∣φ n→(p∣m↔p∣n)
open scoped Classical in
def W (y m n:ℕ):ℝ:=if fits y m n then (G m n:ℝ)*Z (sig y (φ m) (φ n))*R n else 0
lemma An (l:0<n):0<A n:=Nat.add_pos_left l _
lemma Ab (hy:1<y) (h:m≤y^21000):A m≤y^21001:=by
  have:2≤y:=hy
  calc
    _≤y^21000*2:=by unfold A;linarith[tlb m]
    _≤_:=by rw[show 21001=21000+1 by rfl,pow_succ y 21000];exact Nat.mul_le_mul_left _ this
lemma FLB (hy:100000≤y) (hm:m∈J (y^21000)):(X y:ℝ)*R m≤800000*log y*#(F y m):=by
  obtain ⟨l,r⟩:=mic hm;have v (p) (h:p∈P (X y/m) \ P (y^21000)):A (m*p)+φ m=A m*p:=by obtain ⟨a,b⟩:=mdf h;exact lin l (pl _ _ a) (r.trans_lt (lt_of_not_ge fun hh=>b (mple ⟨hh,pl _ _ a⟩)))
  rw[F,card_image_of_injOn (by
    intro i hi j hj e;apply Nat.eq_of_mul_eq_mul_left (An l);rwa[←v i hi,←v j hj,add_left_inj])]
  have e:=cp (by omega:16≤y) (b:=21000) (a:=100000) (by decide) hy (mem_Icc.mpr ⟨l,r.trans (pp y (by omega) _ _ (by decide))⟩)
  rw[show (8:ℝ)*↑(100000:ℕ)=800000 by norm_num] at e
  exact e
lemma wpos (y m n):0≤W y m n:=by have:=z1 (S:=sig y (φ m) (φ n)) fun i hi=>pl y i (mf hi).1;unfold W R;split<;>positivity
lemma collision {K:ℝ} (hy:1<y) (hm:m∈J (y^21000)) (hn:n∈J (y^21000)) (xm:z (A m)≤K) (xn:z (A n)≤K) (h:m<n):(#(F y m∩F y n):ℝ)*Z (P y)^2≤(24*(K*K*4)^2)*(X y*R m)*W y m n:=by
  have m0:=(mic hm).1;have n0:=(mic hn).1;have kl:=(z1 (pf _)).trans xm;have zt:=wpos y m n;have x0:0<X y:=by unfold X;positivity
  have i x (hx:x∈F y m∩F y n):=And.intro (Fmem hy hm (mem_inter.mp hx).1) (Fmem hy hn (mem_inter.mp hx).2);obtain e|⟨t,ht⟩:=(F y m∩F y n).eq_empty_or_nonempty
  · rw[e,card_empty,Nat.cast_zero,zero_mul];unfold R;positivity
  obtain ⟨⟨_,t1,t2⟩,_,t3,t4⟩:=i t ht;have hf:fits y m n:=⟨h,(t1.symm.of_dvd (Nat.gcd_dvd_left ..)).trans (t3.of_dvd (Nat.gcd_dvd_right ..)),fun p hp r s=>((t2 p hp).2 r).symm.trans ((t4 p hp).2 s)⟩;let M:=Nat.lcm (A m) (A n)
  have dl:M∣A m*A n:=Nat.lcm_dvd_mul ..;have mp:=Nat.pos_of_ne_zero (Nat.lcm_ne_zero (An m0).ne' (An n0).ne');have dn:=Nat.mul_pos (An m0) (An n0);have bound:M^2*y^32≤4*X y:=by
    have a:=(ldv dn dl).trans (Nat.mul_le_mul (Ab hy (mic hm).2) (Ab hy (mic hn).2));refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left a 2)).trans ?_
    rw[←pow_add,←pow_mul,←pow_add];exact (pp y hy _ 100000 (by decide)).trans (Nat.le_mul_of_pos_left _ (by decide))
  have c:=sift (A:=F y m∩F y n) (a:=φ m) (b:=φ n) hy mp bound dl dn.ne' (fun x hx=>⟨(i x hx).1.1,fun p hp e=>e.elim (fun w=>dml (((i x hx).1.2.2 p hp).1 w) _) (fun w=>dvd_mul_of_dvd_right (((i x hx).2.2.2 p hp).1 w) _)⟩) (fun x hx v hv=>Nat.mod_lcm ((i x hx).1.2.1.trans (i v hv).1.2.1.symm) ((i x hx).2.2.1.trans (i v hv).2.2.1.symm))
  have zS:=z1 (S:=sig y (φ m) (φ n)) fun i hi=>pl y i (mf hi).1;have a:=z1 (pf (A m));have b:=z1 (pf (A n));have b1:=z1 (pf (A m*A n));have b2:=z1 (pl 4);have b3:z (A m*A n)≤K*K:=(zz ..).trans (by gcongr)
  replace c:=c.trans (show _≤6*(↑(4*X y):ℝ)*(K*K*4)^2*Z (sig y (φ m) (φ n)) by gcongr;exact ze)
  have l:(m:ℝ)*n≤(G m n:ℝ)*M:=by norm_cast;unfold G M;rw[Nat.gcd_mul_lcm];exact Nat.mul_le_mul (Nat.le_add_right ..) (Nat.le_add_right ..)
  rw[W,ite_eq_left hf,R,R];apply mrr _ (show 0<(m:ℝ)*n by positivity)
  refine (ml l (show (0:ℝ)≤(#(F y m∩F y n):ℝ)*Z (P y)^2 by positivity)).trans ?_
  rw[Nat.cast_mul,Nat.cast_ofNat] at c;convert (mr c (Nat.cast_nonneg (α:=ℝ) (G m n))) using 1
  · ring
  · field_simp;ring
def rich (y:ℕ) (K:ℝ) (S:FS):Prop:=log y≤K*H S∧∀m∈S,m∈J (y^21000)∧z (A m)≤K∧∑n∈S,W y m n≤K*Z (P y)
lemma density {D:Set ℕ} {k:ℕ} {C:ℝ} (hk:1≤k) (hc:0<C) (h:∀ᶠ y:ℕ in atTop,(y^k:ℕ)≤C*(D∩Set.Iio (4*y^k)).ncard):0<D.lowerDensity:=by
  let c:=4*(2:ℝ)^k*C;have pc:0<c:=by unfold c;positivity
  refine lt_of_lt_of_le (inv_pos.mpr pc) (le_liminf_of_le (isCoboundedUnder_ge_of_le _ (x:=1) ?_) ?_)
  · intro n
    simp only[Set.partialDensity,Set.inter_univ,Set.univ_inter,Set.ncard_Iio_nat]
    exact div_le_one_of_le₀ (by exact_mod_cast (Set.ncard_le_ncard Set.inter_subset_right (Set.finite_Iio n)).trans_eq (Set.ncard_Iio_nat n)) (by positivity)
  obtain ⟨m,hm⟩:=eventually_atTop.1 h;filter_upwards[eventually_ge_atTop (4*(m+1)^k)] with b hb;let f (i:ℕ):=4*i^k≤b
  have l (j:ℕ) (h:f j):j≤b:=(Nat.le_self_pow (Nat.ne_of_gt hk) j).trans ((Nat.le_mul_of_pos_left _ (by decide:0<4)).trans h)
  let y:=Nat.findGreatest f b;have h1:m+1≤y:=Nat.le_findGreatest (l _ hb) hb;have h2:f y:=Nat.findGreatest_spec (l _ hb) hb
  have h3:b<4*(y+1)^k:=lt_of_not_ge fun h'=>(Nat.lt_succ_self y).not_ge (Nat.le_findGreatest (P:=f) (l _ h') h');have u:b≤4*2^k*y^k:=h3.le.trans (by rw[mul_assoc,←mul_pow];gcongr;omega)
  have v:0<(b:ℝ):=by have:=show 0<b from lt_of_lt_of_le (by positivity) hb;positivity
  simp only[Set.partialDensity,Set.inter_univ,Set.univ_inter,Set.ncard_Iio_nat];rw[←one_div,div_le_div_iff₀ pc v,one_mul]
  have w:(y^k:ℕ)≤C*(D∩Set.Iio b).ncard:=(hm y (by omega)).trans (ml (Nat.cast_le.mpr (Set.ncard_le_ncard (Set.inter_subset_inter_right _ (Set.Iio_subset_Iio h2)) (Set.finite_Iio b |>.inter_of_right D))) hc.le)
  have z:(b:ℝ)≤4*(2:ℝ)^k*(y^k:ℕ):=by exact_mod_cast u
  unfold c;linarith only[z,ml w (show 0≤4*(2:ℝ)^k by positivity)]
lemma enough {K:ℝ} (hk:1≤K) (h:∀ᶠ y in atTop,∃S,rich y K S):0<(Set.range fun n=>n+Nat.totient n).lowerDensity:=by
  let L:=24*(K*K*4)^2;let C:=1+L*K*800000;have l:0<L:=by unfold L;positivity
  have c:1≤C:=by unfold C;exact le_add_of_nonneg_right (by positivity)
  refine density (k:=100000) (C:=K*800000*(1+2*C)) (by decide) (by positivity) ?_
  filter_upwards[h,eventually_ge_atTop 100000] with y h' hy;have yp:1<y:=by omega
  have xp:0<(X y:ℝ):=by unfold X;positivity
  have lp:0<log y:=log_pos (by exact_mod_cast yp)
  have zp:=lp.trans_le (logZ y);obtain ⟨S,a,b⟩:=h';have u:=unionLB (S:=S) (F y) C c (by
    intro m hm;obtain ⟨m0,m1,m2⟩:=b _ hm;apply mrr _ (pow_pos zp 2)
    have p:=sum_le_sum (s:=S.filter (m<·)) fun n hn=>collision yp m0 (b n (mf hn).1).1 m1 (b n (mf hn).1).2.1 (mf hn).2;rw[←sum_mul,←mul_sum] at p
    have t:=(ssub (filter_subset (m<·) S) (fun n _ _=>wpos y m n)).trans m2
    have r:=(FLB hy m0).trans (mr (ml (logZ _) (by norm_num:(0:ℝ)≤800000)) (ncn _))
    refine p.trans ((ml t (by unfold R;positivity)).trans ?_)
    change L*_*_≤_;unfold C;nlinarith only[mr r (by positivity:0≤L*K*Z (P y)),show 0≤(#(F y m):ℝ)*Z (P y)^2 by positivity])
  have v:=sle fun i hi=>FLB hy (b i hi).1;rw[←mul_sum,←mul_sum] at v;have d:(#(S.biUnion (F y)):ℝ)≤((Set.range fun n=>n+φ n)∩Set.Iio (4*X y)).ncard:=by
    norm_cast;rw[←Set.ncard_coe_finset];refine Set.ncard_le_ncard ?_ ((Set.finite_Iio _).inter_of_right _);intro i hi;obtain ⟨m,hm,hi⟩:=mem_biUnion.mp hi;refine ⟨?_,(Fmem yp (b _ hm).1 hi).1⟩;obtain ⟨p,_,rfl⟩:=mem_image.mp hi
    exact ⟨m*p,rfl⟩
  apply mll _ lp;have w:=(mr a xp.le);have r:=v.trans (ml (u.trans (ml d (by positivity))) (by positivity))
  unfold H at w;linarith only[w,ml r (show 0≤K by linarith)]
abbrev δ:ℝ:=1/24000
abbrev ρ (n:ℕ):ℝ:=(n:ℝ)^(-δ)
abbrev cost (S:FS):=∑p∈S,ρ p
abbrev small (y n:ℕ):={p∈P y | p∣n}
lemma rho0 (n):0≤ρ n:=by unfold ρ;positivity
lemma rho1 (h:0<n):ρ n≤1:=Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast h) (by norm_num [δ])
lemma rho2 (hp:p.Prime):ρ p≤ρ 2:=Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp.two_le) (by norm_num [δ])
lemma rholt:ρ 2<1:=rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num [δ])
lemma rhom (d n):ρ (d*n)=ρ d*ρ n:=by simp[ρ,Real.mul_rpow]
lemma rhorev (h:0<d) (a:d≤n):ρ n≤ρ d:=Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast a) (by norm_num [δ])
lemma rholb (_hy:1<y) (ha:n≤y^24000) (hn:0<n):R y≤ρ n:=by refine le_trans ?_ (rhorev hn ha);rw[ρ,Nat.cast_pow,←Real.rpow_natCast_mul (by positivity),show (↑(24000:ℕ):ℝ)*-δ=-1 by norm_num [δ],rpow_neg_one]
lemma rhr (h:0<n):R n≤ρ n^2:=by
  rw[R,←Real.rpow_neg_one,ρ,←Real.rpow_mul_natCast (by positivity)]
  exact rpow_le_rpow_of_exponent_le (by exact_mod_cast h) (by norm_num [δ])
abbrev B0:=∑' i:ℕ,(i:ℝ)^(-δ-1)
lemma rsum (S:FS) (hs:Ps S):∑p∈S,ρ p*R p≤B0:=by
  refine le_trans ?_ ((Real.summable_nat_rpow.mpr (by norm_num [δ]:-δ-1< -1)).sum_le_tsum S (by intros;positivity))
  exact le_of_eq (sum_congr rfl fun i hi=>by rw[Real.rpow_sub_one (by exact_mod_cast (hs i hi).ne_zero),div_eq_mul_inv])
lemma Bp:0≤B0:=by unfold B0;exact tsum_nonneg fun _=>by positivity
abbrev bound (b:ℝ):=exp ((1-ρ 2)⁻¹*b)
lemma gZ {b:ℝ} (hs:Ps S) (hc:cost S≤b):Z S≤bound b∧∀T,(∀i∈T,i∈Nat.factoredNumbers S)→∑i∈T,ρ i≤bound b:=by
  have v (i:ℕ) (hi:i∈S):=rho2 (hs i hi);have u:=sub_pos.mpr rholt;have q:∏i∈S,(1-ρ i)⁻¹≤bound b:=by
    have t i:=mnn (inv_nonneg.mpr u.le) (rho0 i)
    refine (prod_le_prod₀ (fun i hi=>inv_nonneg.mpr (sub_nonneg.mpr (rho1 (hs i hi).pos))) (g:=fun i=>1+(1-ρ 2)⁻¹*ρ i) fun i hi=>?_).trans ((prod_one_add_le_exp_sum _ t).trans ?_)
    · have l:=sub_pos.mpr ((v i hi).trans_lt rholt)
      rw[inv_le_iff_one_le_mul₀ l];have z:=ml (v i hi) (t i);linarith only[z,congrArg (·*ρ i) (inv_mul_cancel₀ u.ne')]
    rw[←mul_sum];exact exp_le_exp.mpr (ml hc (by positivity))
  refine ⟨le_trans ?_ q,fun T h=>(euler δ (by norm_num [δ]) hs h).trans q⟩
  refine prod_le_prod₀ (fun i hi=>by have:=ep (hs i hi);positivity) fun i hi=>?_
  have l:0<(i:ℝ):=by exact_mod_cast (hs i hi).pos
  have r:R i≤ρ i:=(rhr (hs i hi).pos).trans (by nlinarith[rho0 i,rho1 (hs i hi).pos])
  rw[←one_div,le_div_iff₀ (sub_pos.mpr ((v _ hi).trans_lt rholt))];have f:=ep (hs i hi);have d:=e1 (hs i hi);unfold R at r;rw[←one_div,div_le_iff₀ l] at r;linarith only[congrArg (·*ρ i) d,mr r f.le]
lemma tailcost (hy:1<y) (hn:n≤y^24000):cost n.primeFactors≤cost (small y n)+24000:=by
  let s:=n.primeFactors \ P y;have hs:#s≤24000:=by
    by_cases h:n=0
    · simp[s,h]
    have a:y^(#s)≤val s:=by rw[←prod_const];exact prod_le_prod fun p hp=>le_of_not_gt fun l=>(mdf hp).2 (mple ⟨l.le,pf n p (mdf hp).1⟩)
    have b:val s∣n:=(prod_dvd_prod_of_subset _ _ _ sdiff_subset).trans (Nat.prod_primeFactors_dvd _);exact (Nat.pow_le_pow_iff_right hy).mp (a.trans ((ldv (Nat.pos_of_ne_zero h) b).trans hn))
  have r:n.primeFactors⊆small y n∪s:=by
    intro p hp;by_cases h:p∈P y
    · exact mem_union_left _ (mfr ⟨h,Nat.dvd_of_mem_primeFactors hp⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hp,h⟩)
  refine (ssub r (fun i _ _=>rho0 i)).trans (le_trans (le_of_le_of_eq (le_add_of_nonneg_right (sum_nonneg (s:=small y n∩s) (fun i _=>rho0 i))) (sum_union_inter ..)) ?_)
  refine add_le_add le_rfl ((sum_le_sum (g:=fun _=>(1:ℝ)) (fun i hi=>rho1 (pf n i (mdf hi).1).pos)).trans ?_);simpa using (show (#s:ℝ)≤24000 by exact_mod_cast hs)
lemma rge (h:p.Prime):e p/(1+e p)=R p:=by rw[←e1 h,R,mul_comm (p:ℝ),div_mul_eq_div_div,div_self (ep h).ne',one_div]
lemma re (hp:p.Prime):R p≤e p:=by
  have t:(1:ℝ)<p:=by exact_mod_cast hp.one_lt
  exact inv_anti₀ (sub_pos.mpr t) (by linarith)
lemma rwval (s:FS):R (val s)=wt s R:=by simp[wt,R,val]
abbrev smallk (y:ℕ) (s:FS):=s⊆P y∧val s≤y^8∧cost s≤8*(1+B0)∧H s≤1/10^13
lemma cof:∃D:ℝ,1≤D∧∀ᶠ y:ℕ in atTop,∃T:Finset FS,(∀s∈T,smallk y s)∧log y≤D*∑s∈T,R (val s):=by
  have b:=Bp;let c:=8*(1+B0);have pc:0<c:=by unfold c;positivity
  obtain ⟨L,hL⟩:=eventually_atTop.1 (((tendsto_rpow_neg_atTop (by norm_num [δ]:0<δ)).comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds (by positivity:(0:ℝ)<(1/10^13)/c)))
  have zz:=z1 (pl L);have bo:1≤bound c:=one_le_exp (mnn (inv_nonneg.mpr (sub_nonneg.mpr rholt.le)) pc.le);refine ⟨4*Z (P L)*bound c,by nlinarith,?_⟩
  filter_upwards[eventually_gt_atTop 1] with y hy;let s:=P y \ P L;have hs:Ps s:=fun i hi=>pl y i (mdf hi).1;have sub:s⊆P y:=sdiff_subset;let t:=(cut s y).filter fun r=>cost r≤c;have lt (r) (hr:r∈t):smallk y r:=by
    obtain ⟨h1,h2⟩:=mf hr;obtain ⟨h3,h4⟩:=mf h1;have v:=mpw h3;refine ⟨v.trans sub,h4,h2,?_⟩;have e:H r≤((1/10^13)/c)*cost r:=by
      rw[cost,mul_sum];refine sle fun i hi=>(rhr (hs _ (v hi)).pos).trans ?_;have u:=(hL i (le_of_not_gt fun g=>(mdf (v hi)).2 (mple ⟨g.le,hs _ (v hi)⟩))).le
      rw[sq];exact mr u (rho0 i)
    exact e.trans ((ml h2 (by positivity)).trans_eq (div_mul_cancel₀ _ pc.ne'))
  refine ⟨t,lt,?_⟩;have u:=kept hy sub e (fun i hi=>(ep (hs i hi)).le) (fun i hi=>by
    rw[rge (hs i hi),R,←one_div];gcongr;norm_num)
  have v:c*∑r∈cut s y,wt r e≤c*∑r∈t,wt r e+Z s*B0:=by
    have w:=moment s e ρ (fun i hi=>(ep (hs i hi)).le);have g:∑r∈cut s y,wt r e*cost r≤Z s*B0:=by
      refine (ssub (filter_subset _ _) ?_).trans (w.le.trans (ml ?_ (zp1 (z1 hs))))
      · exact fun r hr _=>mnn (pnn fun i hi=>(ep (hs _ (mpw hr hi))).le) (sum_nonneg fun i _=>rho0 i)
      exact (sum_congr rfl fun i hi=>by rw[rge (hs i hi),mul_comm]).le.trans (rsum s hs)
    refine le_trans ?_ (add_le_add le_rfl g);unfold t;rw[sum_filter (s:=cut s y),mul_sum,mul_sum,←sum_add_distrib];refine sle fun r hr=>?_
    have a:0≤wt r e:=pnn fun i hi=>(ep (hs _ (mpw (mf hr).1 hi))).le;split
    · exact le_add_of_nonneg_right (mnn a (sum_nonneg fun i _=>rho0 i))
    next h=>rw[mul_zero,zero_add,mul_comm];exact ml (le_of_not_ge h) a
  have h:Z s≤4*∑r∈t,wt r e:=by have z:=z1 hs;apply mll _ pc;unfold c at v pc ⊢;change Z s≤_ at u;linarith only[v,ml u pc.le,mnn (zp1 z) b,z]
  have f:∑r∈t,wt r e≤bound c*∑r∈t,R (val r):=by
    rw[mul_sum];refine sle fun r hr=>?_;have a:=(lt r hr);have p:Ps r:=fun i hi=>pl y i (a.1 hi);refine le_trans ?_ (mr (gZ p a.2.2.1).1 (by unfold R;positivity))
    rw[rwval,wt,Z,mass,wt,←prod_mul_distrib];exact le_of_eq (prod_congr rfl fun i hi=>by rw[←e1 (p _ hi),R];have:=(p _ hi).pos;field_simp)
  have q:=(logZ y).trans ((zm (show P y⊆s∪P L by unfold s;grind) (fun i hi=>(mem_union.mp hi).elim (hs i) (pl L i))).trans (zu hs (pl L)))
  linarith only[q,mr (h.trans (ml f (by norm_num))) (zp1 zz)]
lemma aps {a:ℕ} (hy:1<y) (ly:1≤log y) (ha:100≤a) (hb:a≤5000) (hd:0<d) (hu:d^2*y^32≤y^a) (hs:S⊆Q y a) (hc:∀p∈S,∀q∈S,p≡q [MOD d]):H S≤10^7*(z d)^2*R d:=by
  rw[R,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  refine (primeAP hy ly (by omega) hd hs hu hc).trans ?_
  gcongr;have:(a:ℝ)≤5000:=by exact_mod_cast hb
  linarith
lemma ap1 {a:ℕ} (hy:1<y) (ly:1≤log y) (ha:100≤a) (hb:a≤5000) (hp:p∈P y) (hs:S⊆Q y a) (hc:∀i∈S,∀j∈S,i≡j [MOD p]):H S≤10^8*R p:=by
  have h:=pl _ _ hp;have t:p^2*y^32≤y^a:=(Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (pbd hp) 2)).trans (by rw[←pow_add];exact pp y hy _ _ (by omega))
  refine (aps hy ly ha hb h.pos t hs hc).trans ?_;have l:z p≤2:=by rw[z,h.primeFactors,Z,mass,prod_singleton];linarith[e2 h]
  exact mr (by nlinarith[z1 (pf p)]) (by unfold R;positivity)
lemma apr (h:p.Prime) (g:p∣m→¬p*p∣m) (hq:0< m) {i j k:ℕ} (hi:i.Prime) (hj:j.Prime) (l:m< i) (r:m<j) (a:p^k∣A (m*i)) (b:p^k∣A (m*j)) (hk:k=1∧¬p∣m∨k=2):i≡j [MOD p]:=by
  have e:=(a.modEq_zero_nat.trans b.zero_modEq_nat).add_right (φ m);rw[lin hq hi l,lin hq hj r] at e;have t:¬p^k∣A m:=by
    intro h';have w:=(Nat.dvd_add_right a).mp (show p^k∣A (m*i)+φ m by rw[lin hq hi l];exact dml h' _)
    have z:=(Nat.dvd_add_left w).mp h';rcases hk with ⟨rfl,hk⟩|rfl
    · exact hk (by simpa using z)
    · rw[sq] at z;exact g (dvd_of_mul_left_dvd z) z
  rcases hk with ⟨rfl,_⟩|rfl
  · rw[pow_one] at e t
    exact e.cancel_left_of_coprime (h.coprime_iff_not_dvd.mpr t)
  rw[sq] at t e;by_cases d:p∣A m
  · obtain ⟨q,hq⟩:=d
    rw[hq,mul_assoc,mul_assoc] at e;exact (Nat.ModEq.mul_left_cancel' h.ne_zero e).cancel_left_of_coprime (h.coprime_iff_not_dvd.mpr fun a=>t (by rw[hq];exact mul_dvd_mul_left _ a))
  exact (e.of_dvd (dvd_mul_right p p)).cancel_left_of_coprime (h.coprime_iff_not_dvd.mpr d)
lemma avcost (hy:1<y) (ly:1≤log y) {a:ℕ} (ha:100≤a) (hb:a≤5000) (hs:S⊆P y) (f:ℕ→FS) (w:ℕ→ℝ) (hw:∀p,0≤w p) (hf:∀q,f q⊆S) (hc:∀p∈S,∀i∈Q y a,∀j∈Q y a,p∈f i→p∈f j→i≡j [MOD p]):∑i∈Q y a,R i*(∑p∈f i,w p)≤10^8*∑p∈S,w p*R p:=by
  have e i:∑p∈f i,w p=∑p∈S,if p∈f i then w p else 0:=by rw[←sum_filter,filter_mem_eq_inter,ier (hf i)]
  simp_rw[e,mul_sum];rw[sum_comm];refine sle fun p hp=>?_
  have h:=ap1 hy ly ha hb (hs hp) (filter_subset (fun i=>p∈f i) _) (fun i hi j hj=>hc p hp i (mf hi).1 j (mf hj).1 (mf hi).2 (mf hj).2)
  simp only[mul_ite,mul_zero,←sum_filter,←sum_mul];unfold H at h;linarith only[mr h (hw p)]
abbrev E0:ℝ:=10^12*(1+B0)
lemma Ep:0<E0:=by have:=Bp;unfold E0;positivity
def ok (y:ℕ) (s:FS) (m q:ℕ):=cost (small y (q-1))≤E0∧cost (small y (A (m*q)) \ s)≤E0∧∀p∈s,¬p∣q-1∧¬p*p∣A (m*q)
open scoped Classical in
def good (y a:ℕ) (s:FS) (m:ℕ):={q∈Q y a | ok y s m q}
lemma extH {a:ℕ} (hy:100000≤y) (ly:1≤log y) (ha:100≤a) (hb:a≤5000) (hs:smallk y S) (h:0< m) (hm:m≤y^a) (sq:Squarefree m) (sm:small y m⊆S):1/64≤H (good y a S m):=by
  classical
  have py:1<y:=by omega
  let f (i:ℕ):=small y (i-1);let g i:=small y (A (m*i)) \ S;let v (i:ℕ):={p∈S | p∣i-1};let w i:={p∈S | p*p∣A (m*i)};have t i (hi:i∈Q y a):=hm.trans_lt (memQ.mp hi).2.1
  have h1 (p i:ℕ) (hi:i∈Q y a) (l:p∣i-1):1≡i [MOD p]:=(Nat.modEq_iff_dvd' (memQ.mp hi).1.one_le).mpr l;have u p (hp:p∈P y) (_:p∣m):¬p*p∣m:=fun d=>(pl _ _ hp).not_isUnit (sq p d)
  have r:=avcost py ly ha hb (Finset.Subset.refl (P y)) f ρ rho0 (fun _=>filter_subset ..) (fun p _ i hi j hj b c=>(h1 p i hi (mf b).2).symm.trans (h1 p j hj (mf c).2))
  have z:=avcost py ly ha hb (Finset.Subset.refl (P y)) g ρ rho0 (fun _=>sdiff_subset.trans (filter_subset ..)) (fun p hp i hi j hj b c=>apr (pl y p hp) (u p hp) h (memQ.mp hi).1 (memQ.mp hj).1 (t _ hi) (t _ hj) (k:=1) (by rw[pow_one];have d:=(mf (mdf b).1).2;exact d) (by rw[pow_one];have d:=(mf (mdf c).1).2;exact d) (Or.inl ⟨rfl,fun l=>(mdf b).2 (sm (mfr ⟨hp,l⟩))⟩))
  have l:=avcost py ly ha hb hs.1 v (fun _=>1) (fun _=>zero_le_one) (fun _=>filter_subset ..) (fun p _ i hi j hj b c=>(h1 p i hi (mf b).2).symm.trans (h1 p j hj (mf c).2))
  have j:=avcost py ly ha hb hs.1 w (fun _=>1) (fun _=>zero_le_one) (fun _=>filter_subset ..) (fun p hp i hi j hj b c=>apr (pl y p (hs.1 hp)) (u p (hs.1 hp)) h (memQ.mp hi).1 (memQ.mp hj).1 (t _ hi) (t _ hj) (k:=2) (by rw[pow_two];exact (mf b).2) (by rw[pow_two];exact (mf c).2) (Or.inr rfl))
  simp only[sum_const,nsmul_eq_mul,mul_one,one_mul] at j l;have k i (_:i∈Q y a):E0*R i≤E0*(if ok y S m i then R i else 0)+R i*cost (f i)+R i*cost (g i)+E0*(R i*#(v i))+E0*(R i*#(w i)):=by
    have e:=Ep;have o:0≤R i:=by unfold R;positivity
    have f0:0≤cost (f i):=sum_nonneg fun _ _=>rho0 _;have g0:0≤cost (g i):=sum_nonneg fun _ _=>rho0 _;split
    · exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl (by positivity)) (by positivity)) (by positivity)) (by positivity)
    next h'=>
      by_cases ff:E0≤cost (f i)
      · have:=ml ff o;nlinarith[mnn g0 o,show 0≤E0*(R i*#(v i))+E0*(R i*#(w i)) by positivity]
      by_cases gg:E0≤cost (g i)
      · have:=ml gg o;nlinarith[mnn f0 o,show 0≤E0*(R i*#(v i))+E0*(R i*#(w i)) by positivity]
      have a:(1:ℝ)≤#(v i)+(#(w i):ℝ):=by
        norm_cast;by_contra! d;have a:v i=∅:=card_eq_zero.mp (by omega)
        have b:w i=∅:=card_eq_zero.mp (by omega)
        exact h' ⟨(lt_of_not_ge ff).le,(lt_of_not_ge gg).le,fun p hp=>⟨fun t=>(show p∉v i by simp[a]) (mfr ⟨hp,t⟩),fun t=>(show p∉w i by simp[b]) (mfr ⟨hp,t⟩)⟩⟩
      linarith only[ml a (mnn e.le o),mnn o f0,mnn o g0]
  have d:=sle k;rw[sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←sum_filter,←mul_sum,←mul_sum] at d;have hh:=hs.2.2.2;have rr:=rsum _ (pl y)
  have ll:=primeH (a:=a) (by omega) (by omega:4*a≤y)
  apply mll _ Ep;change E0*_≤E0*∑i∈good y a S m,R i;unfold good;unfold H at hh ll;unfold cost at d;have e:=Ep;have b:=Bp
  linarith only[d,r,z,rr,b,ml ll e.le,ml j e.le,ml l e.le,ml hh e.le,show E0=10^12*(1+B0) from rfl]
variable {r q k u v a i j:ℕ}
lemma Rmul (a b):R (a*b)=R a*R b:=by simp[R,mul_comm]
lemma fact (h:0< m) (p':p.Prime) (l:m<p):φ (m*p)=φ m*(p-1):=by rw[Nat.totient_mul (p'.coprime_iff_not_dvd.mpr (ndv h l)).symm,Nat.totient_prime p']
lemma sqv (h:Ps S):Squarefree (val S):=squarefree_prod_of_pairwise_isCoprime (fun i hi j hj hij=>Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (h i hi) (h j hj)).mpr hij)) fun i hi=>(h i hi).squarefree
lemma biginj (hp:p.Prime) (hq:q.Prime) (_l:0< m) (l':0<n) (_h:m<q) (j:n<p) (eq:m*p=n*q):m=n∧p=q:=by have d:p∣n*q:=eq ▸ dvd_mul_left ..;have b:=(hq.dvd_iff_eq hp.ne_one).mp ((hp.dvd_mul.mp d).resolve_left (ndv l' j));subst q;exact ⟨Nat.eq_of_mul_eq_mul_right hp.pos eq,rfl⟩
abbrev rs (y:ℕ) (s:FS):=good y 100 s (val s)
abbrev qs (y:ℕ) (s:FS) (r:ℕ):=good y 5000 s (val s*r)
lemma gmem (h:q∈good y a S m):q∈Q y a∧ok y S m q:=by classical exact (mf h)
lemma facts (hy:1<y) (hs:smallk y S) (hr:r∈rs y S):(0<val S∧val S≤y^8)∧(r.Prime∧y^100<r∧r≤y^400)∧(0<val S*r∧val S*r≤y^408)∧val S<r∧Squarefree (val S*r)∧small y (val S*r)⊆S:=by
  have s:Ps S:=fun i h=>pl y i (hs.1 h);obtain ⟨pr,l,t⟩:=memQ.mp (gmem hr).1;have h:=vpos s;have u:=hs.2.1;have z:=u.trans_lt ((pp y hy 8 100 (by decide)).trans_lt l)
  refine ⟨⟨h,u⟩,⟨pr,l,t⟩,⟨Nat.mul_pos h pr.pos,?_⟩,z,Nat.squarefree_mul_iff.mpr ⟨(pr.coprime_iff_not_dvd.mpr (ndv h z)).symm,sqv s,pr.squarefree⟩,?_⟩
  · exact (Nat.mul_le_mul u t).trans_eq (by rw[←pow_add])
  intro p hp;obtain ⟨a,b⟩:=mf hp;have pb:=pl _ _ a;have e:¬p∣r:=fun d=>((pbd a).trans_lt ((lp hy (by decide:1≤100)).trans_lt l)).ne ((pr.dvd_iff_eq pb.ne_one).mp d).symm
  rw[←vfac s];exact pb.mem_primeFactors ((pb.dvd_mul.mp b).resolve_right e) h.ne'
lemma qfacts (hy:1<y) (hs:smallk y S) (hr:r∈rs y S) (hq:q∈qs y S r):(q.Prime∧y^5000<q∧q≤y^20000)∧val S*r<q∧val S*r*q∈J (y^21000):=by
  have u:=(facts hy hs hr).2.2.1;obtain ⟨a,b,c⟩:=memQ.mp (gmem hq).1;refine ⟨⟨a,b,c⟩,u.2.trans_lt ((pp y hy 408 5000 (by decide)).trans_lt b),mem_Icc.mpr ⟨Nat.mul_pos u.1 a.pos,(Nat.mul_le_mul u.2 c).trans ?_⟩⟩
  rw[←pow_add];exact pp y hy _ _ (by decide)
abbrev B1:=2*E0+24000
abbrev C:=bound B1
lemma C1:1≤C:=one_le_exp (mnn (inv_nonneg.mpr (sub_nonneg.mpr rholt.le)) (by have:=Ep;unfold B1;positivity))
lemma okA (hy:1<y) (hs:smallk y S) (hr:r∈rs y S) (hq:q∈qs y S r):z (A (val S*r*q))≤C∧∑h∈(A (val S*r*q)).divisors,ρ h≤C:=by
  let n:=A (val S*r*q);have a:n≤y^24000:=(Ab hy (mic (qfacts hy hs hr hq).2.2).2).trans (pp y hy _ _ (by decide))
  have b:cost n.primeFactors≤B1:=by
    refine (tailcost hy a).trans (add_le_add ?_ le_rfl);have t:=ssub (show small y n⊆(small y n \ S)∪S by grind) (fun i _ _=>rho0 i)
    rw[sum_union sdiff_disjoint] at t;have g:cost (small y n \ S)≤E0:=(gmem hq).2.2.1;have d:=hs.2.2.1;unfold cost E0 at g;unfold cost at d ⊢;unfold E0;linarith[Bp]
  have g:=gZ (pf _) b;exact ⟨g.1,g.2 _ fun i hi=>Nat.mem_factoredNumbers'.mpr fun p hp h=>hp.mem_primeFactors (h.trans (dvm hi)) (Nat.mem_divisors.mp hi).2⟩
abbrev box (y:ℕ) (T:Finset FS):=T.sigma fun s=>(rs y s).sigma (qs y s)
abbrev num (v:Σ _:FS,Σ _:ℕ,ℕ):=val v.1*v.2.1*v.2.2
abbrev fam (y:ℕ) (T:Finset FS):=(box y T).image num
lemma famSum {T:Finset FS} (hy:1<y) (h:∀s∈T,smallk y s) (f:ℕ→ℝ):∑n∈fam y T,f n=∑s∈T,∑r∈rs y s,∑q∈qs y s r,f (val s*r*q):=by
  unfold fam box;rw[sum_image]
  · simp_rw[sum_sigma]
  rintro ⟨s,r,q⟩ hs ⟨t,i,j⟩ ht e;simp only[mem_coe,mem_sigma] at hs ht;have a:=facts hy (h _ hs.1) hs.2.1;have b:=facts hy (h _ ht.1) ht.2.1;have c:=qfacts hy (h _ hs.1) hs.2.1 hs.2.2;have d:=qfacts hy (h _ ht.1) ht.2.1 ht.2.2
  change val s*r*q=val t*i*j at e;obtain ⟨e',rfl⟩:=biginj c.1.1 d.1.1 a.2.2.1.1 b.2.2.1.1 (a.2.2.1.2.trans_lt ((pp y hy _ _ (by decide)).trans_lt d.1.2.1)) (b.2.2.1.2.trans_lt ((pp y hy _ _ (by decide)).trans_lt c.1.2.1)) e
  obtain ⟨e'',rfl⟩:=biginj a.2.1.1 b.2.1.1 a.1.1 b.1.1 (a.1.2.trans_lt ((pp y hy _ _ (by decide)).trans_lt b.2.1.2.1)) (b.1.2.trans_lt ((pp y hy _ _ (by decide)).trans_lt a.2.1.2.1)) e'
  have u:=congrArg Nat.primeFactors e'';rw[vfac (fun p hp=>pl _ _ ((h _ hs.1).1 hp)),vfac (fun p hp=>pl _ _ ((h _ ht.1).1 hp))] at u;subst t;rfl
lemma famH {T:Finset FS} (hy:100000≤y) (ly:1≤log y) (h:∀s∈T,smallk y s):∑s∈T,R (val s)≤4096*H (fam y T):=by
  have p:1<y:=by omega
  rw[H,famSum p h,mul_sum];refine sle fun s hs=>?_;have u:=h s hs;have z:Ps s:=fun i hi=>pl _ _ (u.1 hi)
  have lb:1/64≤H (rs y s):=extH hy ly (by decide) (by decide) u (vpos z) (u.2.1.trans (pp y p _ _ (by decide))) (sqv z) (by
      intro i hi;obtain ⟨a,b⟩:=mf hi;rw[←vfac z];exact (pl _ _ a).mem_primeFactors b (vpos z).ne')
  have rn:0≤R (val s):=by unfold R;positivity
  refine (show R (val s)≤64*(R (val s)*H (rs y s)) by nlinarith).trans ?_
  rw[H,mul_sum,mul_sum,mul_sum];refine sle fun r hr=>?_;obtain ⟨_,_,⟨l,r'⟩,_,sq,b⟩:=facts p u hr;have t:1/64≤H (qs y s r):=extH hy ly (by decide) (by decide) u l (r'.trans (pp y p _ _ (by decide))) sq b
  simp_rw[Rmul,←mul_sum];unfold H at t;linarith only[ml t (by unfold R;positivity:0≤R (val s)*R r)]
abbrev excs (y m u q:ℕ):=(sig y (φ m) (φ (u*q))).filter fun p=>¬p∣A m∧¬p∣φ u
abbrev hit (m k r q h:ℕ):=h.Coprime k∧h.Coprime (φ (k*r))∧m<k*r*q∧m≡k*r*q [MOD h]∧h∣A (k*r*q)
lemma overlap (hy:1<y) (hs:smallk y S) (hr:r∈rs y S) (hq:q∈qs y S r) (hm:0< m) (bm:z (A m)≤C) (fit:fits y m (val S*r*q)):∃h∈(A m).divisors,hit m (val S) r q h∧G m (val S*r*q)*Z (sig y (φ m) (φ (val S*r*q)))≤kernel (P y) m (val S)*(C*C)*h*Z (excs y m (val S*r) q):=by
  let k:=val S;let n:=k*r*q;let g:=G m n;let d:=Nat.gcd g k;let h:=g/d;have a:=facts hy hs hr;have b:=qfacts hy hs hr hq;have pp':Ps S:=fun i hi=>pl _ _ (hs.1 hi);have k0:=a.1.1;have zz:φ n=φ k*(r-1)*(q-1):=by rw[show n=k*r*q by rfl,fact a.2.2.1.1 b.1.1 b.2.1,fact k0 a.2.1.1 a.2.2.2.1]
  have gm:g∣A m:=Nat.gcd_dvd_left ..;have gn:g∣A n:=Nat.gcd_dvd_right ..;have dg:d∣g:=Nat.gcd_dvd_left ..;have dk:d∣k:=Nat.gcd_dvd_right ..;have vh:d*h=g:=Nat.mul_div_cancel' dg;have hg:h∣g:=Nat.div_dvd_of_dvd dg
  have vv:k.primeFactors=S:=vfac pp';have s (p) (hp:p.Prime) (hd:p∣k):p∈S:=vv ▸ hp.mem_primeFactors hd k0.ne'
  have hc:h.Coprime k:=Nat.coprime_of_dvd fun p hp ph pk=>((gmem hq).2.2.2 p (s p hp pk)).2 ((mul_dvd_mul (Nat.dvd_gcd (ph.trans hg) pk) ph).trans (show d*h∣A n by rw[vh];exact gn))
  have hf:h.Coprime (φ (k*r)):=by
    refine Nat.coprime_of_dvd fun p hp ph pf=>?_;have pn:p∣n:=(Nat.dvd_add_left (pf.trans (Nat.totient_dvd_of_dvd (dvd_mul_right _ q)))).mp (ph.trans (hg.trans gn));have u:=ldv (Nat.totient_pos.mpr a.2.2.1.1) pf
    have p1:=(u.trans (tlb _)).trans_lt b.2.1;have p2:=((hp.dvd_mul.mp pn).resolve_right (fun d=>p1.ne ((b.1.1.dvd_iff_eq hp.ne_one).mp d).symm))
    have p3:=(hp.dvd_mul.mp p2).resolve_left fun pk=>hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd ph pk);have eq:=(a.2.1.1.dvd_iff_eq hp.ne_one).mp p3;subst p;rw[fact k0 a.2.1.1 a.2.2.2.1,a.2.1.1.dvd_mul] at pf
    exact pf.elim (ndv (Nat.totient_pos.mpr k0) ((tlb _).trans_lt a.2.2.2.1)) (ndv (by have:=a.2.1.1.two_le;omega) (by have:=a.2.1.1.pos;omega))
  refine ⟨h,Nat.mem_divisors.mpr ⟨hg.trans gm,(An hm).ne'⟩,⟨hc,hf,fit.1,fit.2.1.of_dvd hg,hg.trans gn⟩,?_⟩;let I:={p∈P y | p∣φ m∧p∣φ k∧¬p∣m};have di:d.primeFactors⊆S:=vv ▸ (Nat.primeFactors_mono dk k0.ne')
  have d1:=Nat.prod_primeFactors_of_squarefree (Squarefree.squarefree_of_dvd dk (sqv pp'));have ks:(d:ℝ)*Z I≤kernel (P y) m k:=by
    have t:(d:ℝ)=∏p∈P y,if p∣d then (p:ℝ) else 1:=by
      rw[←prod_filter,←Nat.cast_prod]
      have e:{p∈P y | p∣d}=d.primeFactors:=Finset.ext fun i=>⟨fun j=>(pl _ _ (mf j).1).mem_primeFactors (mf j).2 (ne_zero_of_dvd_ne_zero k0.ne' dk),fun j=>mfr ⟨hs.1 (di j),Nat.dvd_of_mem_primeFactors j⟩⟩
      rw[e,d1]
    unfold I;rw[t,Z,mass,prod_filter,←prod_mul_distrib];refine prod_le_prod₀ (fun p hp=>by have:=ep (pl y p hp);split_ifs<;>positivity) fun p hp=>?_
    have pr:=pl y p hp;have pk:p∣n↔p∣k:=by
      have l:=pbd hp;have v:=l.trans_lt ((lp hy (by decide:1≤100)).trans_lt a.2.1.2.1)
      have w:=l.trans_lt ((lp hy (by decide:1≤5000)).trans_lt b.1.2.1)
      simp[n,pr.dvd_mul,mt (a.2.1.1.dvd_iff_eq pr.ne_one).mp v.ne',mt (b.1.1.dvd_iff_eq pr.ne_one).mp w.ne']
    have pk':p∣φ k→p∣φ n:=fun g=>zz.symm ▸ dml (dml g _) _;have f (l:p∣φ m) (r:p∣φ k):=(fit.2.2 p hp l (pk' r)).trans pk;have dv:p∣d↔p∣m∧p∣φ m∧p∣φ k:=by
      constructor
      · intro l
        have pg:=l.trans dg;have pm:=(fit.2.1.dvd_iff pg).mpr (pk.mpr (l.trans dk));have t:=(Nat.dvd_add_right (pk.mpr (l.trans dk))).mp (pg.trans gn);rw[zz,pr.dvd_mul,pr.dvd_mul] at t;have e:=s p pr (l.trans dk)
        exact ⟨pm,(Nat.dvd_add_right pm).mp (pg.trans gm),(t.resolve_right ((gmem hq).2.2.2 p e).1).resolve_right ((gmem hr).2.2.2 p e).1⟩
      · rintro ⟨l,x,y⟩
        have u:=(f x y).mp l;exact Nat.dvd_gcd (Nat.dvd_gcd (dvd_add l x) (dvd_add (pk.mpr u) (pk' y))) u
    unfold localK;rw[if_congr dv rfl rfl];by_cases t:p∣φ m∧p∣φ k
    · by_cases u:p∣m<;>simp[t.1,t.2,u,←f t.1 t.2]
    · by_cases w:p∣φ m
      · have y':¬p∣φ k:=fun j=>t ⟨w,j⟩;simp[y',w]
      · simp[w]
  let E:=excs y m (k*r) q;have he:Ps E:=fun _ hi=>pl _ _ (mf (mf hi).1).1;have si:Ps I:=fun _ hi=>pl _ _ (mf hi).1;have fr:Ps (small y (r-1)):=fun _ hi=>pl _ _ (mf hi).1
  have sz:Z (small y (r-1))≤C:=(gZ fr ((gmem hr).2.1.trans (by unfold B1;have:=Ep;linarith))).1
  have sub:sig y (φ m) (φ n)⊆(I∪(A m).primeFactors)∪(small y (r-1)∪E):=by
    intro p hp;obtain ⟨l,r'⟩:=mf hp;have pr:=pl _ _ l;by_cases t:p∣A m
    · exact mem_union_left _ (mem_union_right _ (pr.mem_primeFactors t (An hm).ne'))
    by_cases x:p∣φ (k*r)
    · have f:=(r'.dvd_iff (dvd_refl _)).mpr (x.trans (Nat.totient_dvd_of_dvd (dvd_mul_right _ q)))
      rw[fact k0 a.2.1.1 a.2.2.2.1,pr.dvd_mul] at x;exact x.elim (fun c=>mem_union_left _ (mem_union_left _ (mfr ⟨l,f,c,fun g=>t (dvd_add g f)⟩))) fun c=>mem_union_right _ (mem_union_left _ (mfr ⟨l,c⟩))
    exact mem_union_right _ (mem_union_right _ (mfr ⟨hp,t,x⟩))
  have pp {s t:FS} (a:Ps s) (b:Ps t):Ps (s∪t):=fun i hi=>(mem_union.mp hi).elim (a i) (b i);have se:=pp fr he;have st:=pp si (pf (A m))
  have zip:=(zm sub (pp st se)).trans ((zu st se).trans (mul_le_mul (zu si (pf _)) (zu fr he) (zp1 (z1 se)) (mnn (zp1 (z1 si)) (zp1 (z1 (pf _))))))
  change (g:ℝ)*Z (sig y (φ m) (φ n))≤kernel _ m k*_*_*Z E;rw[←vh,Nat.cast_mul];have kn:=kpos (pl y) m k;have pe:=z1 he;have pi:=z1 si;have pm:=z1 (pf (A m));have pr:=z1 fr
  calc
    _≤(d:ℝ)*h*(Z I*z (A m)*(Z (small y (r-1))*Z E)):=ml zip (by positivity)
    _=(d*Z I)*(z (A m)*Z (small y (r-1)))*h*Z E:=by ring
    _≤_:=by gcongr
lemma rj (h:p.Prime):e p≤2*R p:=by
  have:=h.pos;rw[R,←div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm,e1 h]
  linarith[e2 h]
lemma sav (y:ℕ):∑s∈cut (P y) y,wt s e*z (val s)^2*R (val s)≤exp (8*B0):=by
  let w p:=e p*(1+e p)^2*R p;have a p (hp:p∈P y):w p≤8*(ρ p*R p):=by
    have b:=pl _ _ hp;have v:=ep b;have u:=e2 b;have l:=(rhr b.pos).trans (show ρ p^2≤ρ p by nlinarith[rho0 p,rho1 b.pos])
    have o:0≤R p:=by unfold R;positivity
    calc
      _≤2*ρ p*(1+1)^2*R p:=by unfold w;gcongr;exact (rj b).trans (by gcongr)
      _=_:=by ring
  have t (s) (hs:s∈(P y).powerset):0≤wt s w:=pnn fun p hp=>by have:=ep (pl y p (mpw hs hp));unfold w R;positivity
  calc
    _=∑s∈cut (P y) y,wt s w:=sum_congr rfl fun s hs=>by
      rw[z,vfac (fun p hp=>pl y p (mpw (mf hs).1 hp)),rwval];simp only[wt,w,prod_mul_distrib,prod_pow,Z,mass]
    _≤∑s∈(P y).powerset,wt s w:=ssub (filter_subset ..) (fun _ h _=>t _ h)
    _≤_:=by
      unfold wt;rw[←prod_one_add]
      refine (prod_le_prod₀ (fun p hp=>by have:=ep (pl y p hp);unfold w R;positivity) (fun p hp=>add_le_add le_rfl (a p hp))).trans ((prod_one_add_le_exp_sum _ (fun p=>by have:=rho0 p;unfold R;positivity)).trans ?_)
      rw[←mul_sum];exact exp_le_exp.mpr (ml (rsum _ (pl _)) (by norm_num))
open scoped Classical in
abbrev Fq (y m k r h:ℕ):={q∈Q y 5000 | hit m k r q h}
lemma modφ {h:ℕ} (a:m≡n [MOD h]) (b:h∣A m) (c:h∣A n):φ m≡φ n [MOD h]:=a.add_left_cancel (b.modEq_zero_nat.trans c.zero_modEq_nat)
lemma qeq {h:ℕ} (hc:h.Coprime (φ u)) (hu:0<u) (hi:i.Prime) (hj:j.Prime) (l:u< i) (r:u<j) (e:φ (u*i)≡φ (u*j) [MOD h]):i≡j [MOD h]:=by rw[fact hu hi l,fact hu hj r] at e;simpa[Nat.sub_add_cancel hi.one_le,Nat.sub_add_cancel hj.one_le] using (mce hc e).add_right 1
abbrev D1:=2*(10^7*C^2)*exp (8*B0)
lemma qavg {h:ℕ} (hy:1<y) (ly:1≤log y) (hu:0<k*r) (ul:k*r≤y^408) (hh:h∈(A m).divisors) (hm:z (A m)≤C) (hb:h≤y^1300):(h:ℝ)*∑q∈Fq y m k r h,Z (excs y m (k*r) q)*R q≤D1:=by
  classical
  let U:=Fq y m k r h;let E:=excs y m (k*r);let K:=cut (P y) y;have f q:E q⊆P y:=fun _ hp=>(mf (mf hp).1).1;have eq q:Z (E q)≤2*∑s∈K with s⊆E q,wt s e:=by
    have p:Ps (E q):=fun i hi=>pl y i (f q hi);refine (kept hy (f q) e (fun i hi=>(ep (p i hi)).le) (fun i hi=>by
      rw[rge (p i hi),R,←one_div];gcongr;norm_num)).trans_eq ?_
    congr 2;ext s;simp only[K,cut,mem_filter,mem_powerset];exact ⟨fun t=>⟨⟨t.1.trans (f q),t.2⟩,t.1⟩,fun t=>⟨t.2,t.1.2⟩⟩
  obtain ⟨hd,hn⟩:=Nat.mem_divisors.mp hh;have ph:=dvp hh;have t i (hi:i∈U):=memQ.mp (mf hi).1;have l i (hi:i∈U):=ul.trans_lt ((pp y hy 408 5000 (by decide)).trans_lt (t i hi).2.1)
  have boundS s (hs:s∈K):(h:ℝ)*H {q∈U | s⊆E q}≤10^7*C^2*(z (val s)^2*R (val s)):=by
    obtain ⟨b,c⟩:=mf hs;have ps:Ps s:=fun p hp=>pl y p (mpw b hp);have vp:=vpos ps;have b:(h*val s)^2*y^32≤y^5000:=by refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul hb c) 2)).trans ?_;rw[←pow_add,←pow_mul,←pow_add];exact pp y hy _ _ (by decide)
    have w:=aps hy ly (by decide) (by decide) (Nat.mul_pos ph vp) b (show {q∈U | s⊆E q}⊆Q y 5000 from (filter_subset ..).trans (filter_subset ..)) (by
        intro i hi j hj;obtain ⟨a,b⟩:=mf hi;obtain ⟨c,d⟩:=mf hj;have g:=(mf a).2;have v:=(mf c).2;have ep p (hp:p∈s):=mf (b hp)
        have co:h.Coprime (val s):=Nat.Coprime.prod_right fun p hp=>((ps p hp).coprime_iff_not_dvd.mpr fun w=>(ep p hp).2.1 (w.trans hd)).symm
        refine (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨qeq g.2.1 hu (t i a).1 (t j c).1 (l i a) (l j c) (modφ (g.2.2.2.1.symm.trans v.2.2.2.1) g.2.2.2.2 v.2.2.2.2),?_⟩
        have co':(val s).Coprime (φ (k*r)):=Nat.Coprime.prod_left fun p hp=>(ps p hp).coprime_iff_not_dvd.mpr (ep p hp).2.2;refine qeq co' hu (t i a).1 (t j c).1 (l i a) (l j c) ?_;rw[Nat.modEq_iff_dvd];rw[val,Nat.cast_prod]
        refine Finset.prod_dvd_of_coprime (fun p hp q hq ne=>?_) (fun p hp=>?_)
        · exact ((Nat.coprime_primes (ps p hp) (ps q hq)).mpr ne).cast
        exact (((mf (ep p hp).1).2.symm).trans (mf (mf (d hp)).1).2).dvd)
    have Z1:=(zsub hd hn).trans hm;have Z2:=z1 (pf h);have Z3:=z1 (pf (val s));have Z4:=z1 (pf (h*val s));have Z5:=(zz h (val s)).trans (mr Z1 (zp1 Z3))
    replace w:=w.trans (show _≤10^7*(C*z (val s))^2*R (h*val s) by
      have:0≤R (h*val s):=by unfold R;positivity
      gcongr)
    rw[Rmul,show R h=(h:ℝ)⁻¹ from rfl] at w;field_simp at w ⊢;linarith
  have w s (hs:s∈K):0≤wt s e:=pnn fun i hi=>(ep (pl y i (mpw (mf hs).1 hi))).le
  refine (ml (sle fun q (_:q∈U)=>mr (eq q) (by unfold R;positivity:0≤R q)) (by positivity:0≤(h:ℝ))).trans ?_
  conv_lhs=>simp only[sum_filter,mul_assoc,sum_mul,ite_mul,zero_mul]
  rw[←mul_sum,sum_comm];refine le_trans ?_ (ml (sav y) (by positivity:0≤2*(10^7*C^2)))
  unfold K at boundS w ⊢;rw[mul_sum (s:=cut (P y) y) (a:=(2:ℝ)),mul_sum,mul_sum];refine sle fun s hs=>?_;simp_rw[←sum_filter,←mul_sum];unfold H at boundS;linarith only[ml (boundS s hs) (w s hs)]
lemma hAP (hd:0<d) (hy:1<y) (a:ℕ) (hs:∀i∈S,d≤ i∧i≤y^a) (hc:∀p∈S,∀q∈S,p≡q [MOD d]):H S*d≤(a+1:ℝ)*y:=by
  let f i:=i/d;have t:Set.MapsTo f S ↑(J (y^a)):=fun i hi=>mem_Icc.mpr ⟨Nat.div_pos (hs i hi).1 hd,(Nat.div_le_self ..).trans (hs i hi).2⟩;have z:Set.InjOn f ↑S:=by
    intro i hi j hj eq;change i/d=j/d at eq;have v:i%d=j%d:=hc _ hi _ hj;exact (Nat.mod_add_div i d).symm.trans ((congrArg₂ (·+·) v (congrArg (d*·) eq)).trans (Nat.mod_add_div ..))
  rw[H,sum_mul];refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (show S.image f⊆J (y^a) by simpa using image_subset_iff.mpr t) (f:=R) (fun _ _ _=>by unfold R;positivity)).trans ((Hub _).trans ?_))
  · rw[sum_image z];refine sle fun i hi=>?_
    have p:0< i:=hd.trans_le (hs i hi).1;have q:=Nat.div_pos (hs i hi).1 hd;unfold f;rw[R,R,←div_eq_inv_mul,←one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast Nat.mul_div_le ..
  rw[Nat.cast_pow,log_pow];have yp:0<(y:ℝ):=by positivity
  nlinarith[log_le_sub_one_of_pos yp,show (1:ℝ)≤y by exact_mod_cast hy.le]
abbrev D2:=10^7*C^2+500
lemma rapp (hy:1<y) (ly:1≤log y) (hd:0<d) (du:d≤y^1300) (zd:z d≤C) (hs:S⊆Q y 100) (hc:∀p∈S,∀q∈S,p≡q [MOD d]):H S≤D2*ρ d^8:=by
  have dc:=C1;have o:=rho0 d;by_cases l:d≤y^2
  · have u:d^2*y^32≤y^100:=(Nat.mul_le_mul_right _ (Nat.pow_le_pow_left l 2)).trans (by
      rw[←pow_mul,←pow_add];exact pp y hy _ _ (by decide))
    refine (aps hy ly (by decide) (by decide) hd u hs hc).trans ?_
    have a:R d≤ρ d^8:=by
      rw[R,←rpow_neg_one,ρ,←rpow_mul_natCast (by positivity)]
      exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) (by norm_num [δ])
    exact mul_le_mul (by have g:=z1 (pf d);unfold D2;nlinarith) a (by unfold R;positivity) (by unfold D2;positivity)
  have p:0<(y:ℝ):=by positivity
  let t:=S.filter (·<d);have v:H t≤R y:=by
    obtain e|⟨i,hi⟩:=t.eq_empty_or_nonempty
    · simp[H,e,R]
    have f:t={i}:=eq_singleton_iff_unique_mem.mpr ⟨hi,fun j hj=>(hc _ (mf hj).1 _ (mf hi).1).eq_of_lt_of_lt (mf hj).2 (mf hi).2⟩;rw[f,H,sum_singleton]
    exact inv_anti₀ p (Nat.cast_le.mpr ((lp hy (by decide:1≤100)).trans (memQ.mp (hs (mf hi).1)).2.1.le))
  have e:=hAP (S:=S.filter (¬·<d)) hd hy 400 (fun i hi=>⟨le_of_not_gt (mf hi).2,(memQ.mp (hs (mf hi).1)).2.2⟩) fun i hi j hj=>hc i (mf hi).1 j (mf hj).1;have z:H S≤402*R y:=by
    have a:(y:ℝ)^2≤d:=by exact_mod_cast (lt_of_not_ge l).le
    have g:=ml a (show 0≤H (S.filter (¬·<d)) by unfold H R;positivity)
    have c:H (S.filter (¬·<d))≤401*R y:=by apply mrr _ (pow_pos p 2);rw[R];field_simp;push_cast at e;nlinarith
    unfold H at c v ⊢;unfold t at v;rw[←sum_filter_add_sum_filter_not S (·<d)];linarith
  refine z.trans (mul_le_mul (by unfold D2;nlinarith[sq_nonneg C]) ?_ (by unfold R;positivity) (by unfold D2;positivity))
  rw[←show ρ (d^8)=ρ d^8 by rw[ρ,ρ,Nat.cast_pow,←rpow_natCast_mul (by positivity),←rpow_mul_natCast (by positivity),mul_comm]]
  exact rholb hy ((Nat.pow_le_pow_left du 8).trans (by rw[←pow_mul];exact pp y hy _ _ (by decide))) (by positivity)
lemma roots {h:ℕ} (hk:0<k) (hp:0<h) (hr:r.Prime) (hi:i.Prime) (hq:q.Prime) (hj:j.Prime) (kr:k<r) (ki:k< i) (l:k*r<q) (b:k*i<j) (a:hit m k r q h) (c:hit m k i j h):∃d∈h.divisors,h≤d^2∧(r≡i [MOD d]∨r≡j [MOD d]):=by
  have t:=a.2.2.2.1.symm.trans c.2.2.2.1;have u:=modφ t a.2.2.2.2 c.2.2.2.2;rw[fact (Nat.mul_pos hk hr.pos) hq l,fact hk hr kr,fact (Nat.mul_pos hk hi.pos) hj b,fact hk hi ki,mul_assoc,mul_assoc (φ k)] at u
  rw[mul_assoc,mul_assoc] at t;have v:=mce a.1 t;have w:=mce (a.2.1.coprime_dvd_right (Nat.totient_dvd_of_dvd (dvd_mul_right k r))) u
  rw[←ZMod.natCast_eq_natCast_iff] at v w;simp only[Nat.cast_mul,Nat.cast_sub hr.one_le,Nat.cast_sub hi.one_le,Nat.cast_sub hq.one_le,Nat.cast_sub hj.one_le,Nat.cast_one] at v w;let g (x:ℕ):=(↑x-(r:ℤ)).natAbs
  have d:h∣g i*g j:=by unfold g;rw[←Int.natAbs_mul,←Int.natCast_dvd_natCast,Int.dvd_natAbs,←ZMod.intCast_zmod_eq_zero_iff_dvd];push_cast;linear_combination ((r:ZMod h)-1)*v-(r:ZMod h)*w
  have f:=ldv (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hp) (Nat.gcd_pos_of_pos_left _ hp)) (Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr d)
  have x (t:ℕ):r≡t [MOD h.gcd (g t)]:=Nat.modEq_iff_dvd.mpr (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right ..)));rcases le_total (h.gcd (g i)) (h.gcd (g j)) with l|l
  · exact ⟨_,Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,hp.ne'⟩,f.trans (by rw[sq];gcongr),Or.inr (x j)⟩
  exact ⟨_,Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,hp.ne'⟩,f.trans (by rw[sq];gcongr),Or.inl (x i)⟩
open scoped Classical in
abbrev Fr (y m h:ℕ) (s:FS):=(rs y s).filter fun r=>(Fq y m (val s) r h).Nonempty
lemma gH {h:ℕ} (hy:1<y) (ly:1≤log y) (hs:smallk y S) (hh:h∈(A m).divisors) (hm:z (A m)≤C) (dm:∑d∈(A m).divisors,ρ d≤C) (hb:h≤y^1300):H (Fr y m h S)≤2*D2*C*ρ h:=by
  classical
  let T:=Fr y m h S;have c:=C1;have dn:0≤D2:=by unfold D2;positivity
  have o:=rho0 h;obtain e|⟨i,hi⟩:=T.eq_empty_or_nonempty
  · change H T≤_;rw[e,H,sum_empty];positivity
  have ph:=dvp hh;let D:={d∈h.divisors | h≤d^2};let U (l d:ℕ):={r∈T | r≡l [MOD d]};have g (l d) (hd:d∈D):H (U l d)≤D2*ρ h*ρ d:=by
    obtain ⟨a,b⟩:=mf hd;have t:=dvm a;have z:=(zsub (t.trans (dvm hh)) (Nat.mem_divisors.mp hh).2).trans hm
    have u:U l d⊆Q y 100:=fun i hi=>(gmem (mf (mf hi).1).1).1;have v:=dvp a
    refine (rapp hy ly v ((ldv ph t).trans hb) z u (fun a ha b hb=>(mf ha).2.trans (mf hb).2.symm)).trans ?_;have r:=rhorev ph b;rw[sq,rhom] at r;rw[mul_assoc]
    exact ml ((pow_le_pow_of_le_one (rho0 d) (rho1 v) (by decide:3≤8)).trans (by rw[pow_succ,sq];exact mr r (rho0 _))) dn
  have p (r) (hr:r∈T):=facts hy hs (mf hr).1;have f r q (hr:r∈T) (hq:q∈Fq y m (val S) r h):=(p r hr).2.2.1.2.trans_lt ((pp y hy 408 5000 (by decide)).trans_lt (memQ.mp (mf hq).1).2.1)
  obtain ⟨j,hj⟩:=(mf hi).2;have e r (hr:r∈T):R r≤∑d∈D,((if r∈U i d then R r else 0)+if r∈U j d then R r else 0):=by
    obtain ⟨q,hq⟩:=(mf hr).2
    obtain ⟨d,hd,b,c⟩:=roots (p i hi).1.1 ph (p r hr).2.1.1 (p i hi).2.1.1 (memQ.mp (mf hq).1).1 (memQ.mp (mf hj).1).1 (p r hr).2.2.2.1 (p i hi).2.2.2.1 (f r q hr hq) (f i j hi hj) (mf hq).2 (mf hj).2
    have u:0≤R r:=by unfold R;positivity
    refine le_trans ?_ (single_le_sum (fun _ _=>by split_ifs<;>positivity) (show d∈D from mfr ⟨hd,b⟩))
    rcases c with c|c<;>simp[U,hr,c]<;>split<;>linarith
  refine (sle e).trans ?_;rw[sum_comm]
  have z:=(ssub (show D⊆(A m).divisors from fun d hd=>Nat.mem_divisors.mpr ⟨(dvm (mf hd).1).trans (dvm hh),(Nat.mem_divisors.mp hh).2⟩) (fun p _ _=>rho0 p)).trans dm
  refine (sum_le_sum (g:=fun d=>2*(D2*ρ h)*ρ d) ?_).trans ?_
  · intro d hd
    rw[sum_add_distrib,←sum_filter,←sum_filter,filter_mem_eq_inter,filter_mem_eq_inter,ier (show U i d⊆T from filter_subset ..),ier (show U j d⊆T from filter_subset ..)]
    unfold H at g;linarith only[g i d hd,g j d hd]
  rw[←mul_sum];linarith only[ml z (show 0≤2*(D2*ρ h) by positivity)]
lemma maxpr (hk:0<k) (hp:r.Prime) (hr:k<r):¬r∣φ (k*r):=by rw[fact hk hp hr,hp.dvd_mul];exact not_or.mpr ⟨ndv (Nat.totient_pos.mpr hk) ((tlb _).trans_lt hr),ndv (by have:=hp.two_le;omega) (by have:=hp.pos;omega)⟩
lemma samepr (hk:0<k) (hp:r.Prime) (hr:k<r) (hu:0<u) (hi:i.Prime) (hl:u< i) (e:k*r*φ (k*r)*A (u*i)=u*i*φ (u*i)*A (k*r)):r≤ i:=by
  by_contra! g;have h:r∣u*i*φ (u*i)*A (k*r):=e ▸ dml (dml (dvd_mul_left ..) _) _;have nr:=maxpr hk hp hr;have a:=ndv hu (hl.trans g);have b:=ndv hi.pos g
  have d:=ndv (Nat.totient_pos.mpr hu) (((tlb _).trans_lt hl).trans g);have f:=ndv (by have:=hi.two_le;omega:0< i-1) (by omega:i-1<r)
  rw[fact hu hi hl,A,hp.dvd_mul,Nat.dvd_add_right (dvd_mul_left r k)] at h;simp only[hp.dvd_mul] at h;tauto
lemma sameL (hk:0<k) (hp:r.Prime) (hr:k<r) (hu:0<u) (hi:i.Prime) (hl:u< i) (e:k*r*φ (k*r)*A (u*i)=u*i*φ (u*i)*A (k*r)):r=i∧k=u:=by
  have a:=le_antisymm (samepr hk hp hr hu hi hl e) (samepr hu hi hl hk hp hr e.symm);subst i;have d:k*φ (k*r)*A (u*r)=u*φ (u*r)*A (k*r):=by apply Nat.eq_of_mul_eq_mul_right hp.pos;linarith only[e]
  have v (l):A (l*r)≡φ (l*r) [MOD r]:=by rw[A,Nat.add_modEq_right_iff];exact dvd_mul_left ..
  have b:=((v u).mul_left (k*φ (k*r))).symm.trans (d.symm ▸ (v k).mul_left (u*φ (u*r)));rw[mul_right_comm u] at b
  exact ⟨rfl,((b.cancel_right_of_coprime (hp.coprime_iff_not_dvd.mpr (maxpr hu hp hl))).cancel_right_of_coprime (hp.coprime_iff_not_dvd.mpr (maxpr hk hp hr))).eq_of_lt_of_lt hr hl⟩
lemma det {h:ℕ} (hy:1<y) (bl:y^1300<h) (bu:u≤y^408) (bv:v≤y^408) (u0:0<u) (v0:0<v) (p:q.Prime) (l:u<q) (p':j.Prime) (l':v<j) (d:h∣A (u*q)) (e:h∣A (v*j)) (w:u*q≡v*j [MOD h]):u*φ u*A v=v*φ v*A u:=by
  have a {t p:ℕ} (t0:0<t) (pr:p.Prime) (tp:t<p) (h':h∣A (t*p)):t*φ t≡t*p*A t [MOD h]:=by
    rw[show t*p*A t=t*(A t*p) by ring,←lin t0 pr tp]
    exact (Nat.right_modEq_add_iff.mpr h').mul_left t
  have t {a b:ℕ} (ha:a≤y^408) (hb:b≤y^408):a*φ a*A b<h:=by
    have w:A b≤y^409:=by
      rw[show 409=408+1 by rfl,pow_succ y 408]
      unfold A;nlinarith[tlb b]
    refine (Nat.mul_le_mul (Nat.mul_le_mul ha ((tlb a).trans ha)) w).trans_lt ?_;rw[←pow_add,←pow_add];exact (pp y hy _ _ (by decide)).trans_lt bl
  have c:=((a u0 p l d).mul_right (A v)).trans ((w.mul_right _).mul_right _);rw[mul_right_comm (v*j)] at c;exact (c.trans ((a v0 p' l' e).symm.mul_right _)).eq_of_lt_of_lt (t bu bv) (t bv bu)
abbrev D3:=D1*(2*D2*C)+20001
lemma Dp:0<D3:=by unfold D3 D1 D2;positivity
abbrev V (y m k r h:ℕ):=(h:ℝ)*∑q∈Fq y m k r h,Z (excs y m (k*r) q)*R q
lemma both {h:ℕ} (hy:1<y) (ly:1≤log y) (ht:smallk y T) (hi:i∈rs y T) (hj:j∈qs y T i) (hs:smallk y S) (hh:h∈(A (val T*i*j)).divisors):∑r∈rs y S,R r*V y (val T*i*j) (val S) r h≤D3*ρ h:=by
  classical
  let m:=val T*i*j;let U:=Fr y m h S;have t:=okA hy ht hi hj;have c:=C1;have b:=rho0 h;have d:0≤D1:=by unfold D1;positivity
  have e:0≤D2:=by unfold D2;positivity
  rw[←sum_subset (show U⊆rs y S from filter_subset ..) (by
    intro r hr hn;have g:Fq y m (val S) r h=∅:=not_nonempty_iff_eq_empty.mp fun v=>hn (mfr ⟨hr,v⟩);simp[V,show Fq y (val T*i*j) (val S) r h=∅ from g])]
  by_cases l:h≤y^1300
  · have g:=gH hy ly hs hh t.1 t.2 l
    refine (sum_le_sum (g:=fun r=>R r*D1) ?_).trans ?_
    · intro r hr
      have a:=(facts hy hs (mf hr).1).2.2.1;exact ml (qavg hy ly a.1 a.2 hh t.1 l) (by unfold R;positivity)
    rw[←sum_mul];unfold H at g;unfold D3;linarith only[mr g d,b]
  obtain z|⟨r,hr⟩:=U.eq_empty_or_nonempty
  · rw[z,sum_empty];exact mnn Dp.le b
  have f:=facts hy ht hi;have j':=qfacts hy ht hi hj;have ah:=dvm hh;have uniq r (hr:r∈U) q (hq:q∈Fq y m (val S) r h):r=i∧j<q∧j≡q [MOD h]:=by
    have a:=facts hy hs (mf hr).1;obtain ⟨p,g⟩:=mf hq;have v:=memQ.mp p;have w:=a.2.2.1.2.trans_lt ((pp y hy 408 5000 (by decide)).trans_lt v.2.1)
    have x:=det hy (lt_of_not_ge l) f.2.2.1.2 a.2.2.1.2 f.2.2.1.1 a.2.2.1.1 j'.1.1 j'.2.1 v.1 w ah g.2.2.2.2 g.2.2.2.1;obtain ⟨eq,k⟩:=sameL f.1.1 f.2.1.1 f.2.2.2.1 a.1.1 a.2.1.1 a.2.2.2.1 x;subst r
    have u:val S*i*j<val S*i*q:=by rw[←k];exact g.2.2.1.trans_eq (by rw[k])
    have o:=modφ g.2.2.2.1 ah g.2.2.2.2;unfold m at o;rw[k] at o;exact ⟨rfl,Nat.lt_of_mul_lt_mul_left u,qeq g.2.1 a.2.2.1.1 j'.1.1 v.1 (by rw[←k];exact j'.2.1) w o⟩
  have sub r (hr:r∈U):r=i:=by obtain ⟨q,hq⟩:=(mf hr).2;exact (uniq r hr q hq).1
  rw[eq_singleton_iff_unique_mem.mpr (show r∈U∧∀x∈U,x=r from ⟨hr,fun x hx=>(sub x hx).trans (sub r hr).symm⟩),sum_singleton];let L:=Fq y m (val S) r h;have g q (hq:q∈L):=(uniq r hr q hq).2
  have p:=hAP (S:=L) (dvp hh) hy 20000 (fun q hq=>⟨le_of_not_gt fun a=>(g q hq).1.ne ((g q hq).2.eq_of_lt_of_lt ((g q hq).1.trans a) a),(memQ.mp (mf hq).1).2.2⟩) (fun q hq t ht=>(g q hq).2.symm.trans (g t ht).2)
  have u:V y m (val S) r h≤(y:ℝ)*(20001*y):=by
    have w q (_:q∈L):Z (excs y m (val S*r) q)*R q≤y*R q:=mr ((zm (fun _ h=>(mf (mf h).1).1) (pl y)).trans (zle (by omega))) (by unfold R;positivity)
    refine (ml (sle w) (ncn h)).trans ?_;rw[←mul_sum];unfold H at p;push_cast at p;linarith only[ml p (Nat.cast_nonneg (α:=ℝ) y)]
  have hp:=dvp hh;have hb:=(ldv (An (mic j'.2.2).1) ah).trans ((Ab hy (mic j'.2.2).2).trans (pp y hy _ 24000 (by decide)))
  refine (ml u (by unfold R;positivity:0≤R r)).trans (le_trans ?_ (mul_le_mul (show 20001≤D3 by unfold D3;exact le_add_of_nonneg_left (by positivity)) (rholb hy hb hp) (by unfold R;positivity) Dp.le))
  have a:=(pp y hy 3 100 (by decide)).trans (facts hy hs (mf hr).1).2.1.2.1.le
  have:0<r:=(facts hy hs (mf hr).1).2.1.1.pos;unfold R;field_simp;exact_mod_cast a
abbrev D4:=C*C*(D3*C)
lemma D4p:0<D4:=by have:=C1;have:=Dp;unfold D4;positivity
lemma row (hy:1<y) (ly:1≤log y) (ht:smallk y T) (hi:i∈rs y T) (hj:j∈qs y T i) (hs:smallk y S):∑r∈rs y S,∑q∈qs y S r,W y (val T*i*j) (val S*r*q)≤D4*(wt S e*kernel (P y) (val T*i*j) (val S)):=by
  classical
  let m:=val T*i*j;let k:=val S;let K:=kernel (P y) m k;let D:=(A m).divisors;let L:=K*(C*C)*R k;let f r q:=Z (excs y m (k*r) q)*R q
  have zz r q:0≤f r q:=mnn (zp1 (z1 (fun p hp=>pl _ _ (mf (mf hp).1).1))) (by unfold R;positivity)
  let g r h q:=if q∈Fq y m k r h then f r q else 0;have gp r h q:0≤g r h q:=by unfold g;split;exact zz _ _;exact le_rfl
  have z:=okA hy ht hi hj;have p:=(mic (qfacts hy ht hi hj).2.2).1;have kp:0≤K:=kpos (pl y) _ _;have lp:0≤L:=by unfold L R;positivity
  have b r (hr:r∈rs y S):∑q∈qs y S r,W y m (k*r*q)≤L*∑h∈D,R r*V y m k r h:=by
    have u:qs y S r⊆Q y 5000:=filter_subset ..;have a h:V y m k r h=(h:ℝ)*∑q∈Q y 5000,g r h q:=by
      rw[V,show (∑q∈Q y 5000,g r h q)=∑q∈Fq y m k r h,f r q by
        unfold g;rw[←sum_filter,filter_mem_eq_inter,ier (filter_subset ..)]]
    simp_rw[a,mul_sum]
    conv_rhs=>rw[sum_comm]
    have nn q (h:ℕ) (_:h∈D):0≤L*(R r*(h*g r h q)):=by have:=gp r h q;unfold R;positivity
    refine le_trans ?_ (ssub u (fun q _ _=>sum_nonneg (nn q)));refine sle fun q t=>?_;by_cases v:fits y m (k*r*q)
    · obtain ⟨h,hh,b,c⟩:=overlap hy hs hr t p z.1 v
      refine le_trans ?_ (single_le_sum (nn q) hh);have hq':q∈Fq y m k r h:=mfr ⟨u t,b⟩;unfold g;rw[W,ite_eq_left v,ite_eq_left hq',Rmul,Rmul];unfold L f K k m
      linarith only[mr c (by unfold R;positivity:0≤R (val S)*R r*R q)]
    rw[W,ite_eq_right v];exact sum_nonneg (nn q)
  have a:=sle b;rw[←mul_sum] at a
  conv_rhs at a=>arg 2;rw[sum_comm]
  have t:=sle fun h (hh:h∈D)=>both hy ly ht hi hj hs hh;rw[←mul_sum] at t;have w:=t.trans (ml z.2 Dp.le);have v:R k≤wt S e:=by rw[show k=val S from rfl,rwval];exact prod_le_prod₀ (fun _ _=>by unfold R;positivity) fun p hp=>re (pl _ _ (hs.1 hp))
  refine a.trans ((ml w lp).trans ?_);change L*_≤D4*(_*K);unfold L D4;linarith only[mr v (by have:=C1;have:=Dp;positivity:0≤K*(C*C)*(D3*C))]
theorem erdos_822 :
    0 < (Set.range fun n => n + Nat.totient n).lowerDensity := by
  obtain ⟨D,d,h⟩ := cof
  have c := C1
  have b := D4p
  let K := D*4096+C+D4
  refine enough (K:=K) (by unfold K; linarith) ?_
  filter_upwards [h,eventually_ge_atTop 100000,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)] with y a hy ly
  have yp : 1 < y := by omega
  obtain ⟨U,u,e⟩ := a
  refine ⟨fam y U, e.trans ((ml (famH hy ly u) (by linarith)).trans ?_),?_⟩
  · have : 0 ≤H (fam y U) := by unfold H R; positivity
    unfold K; nlinarith
  intro m hm
  obtain ⟨⟨s,i,j⟩,v,rfl⟩ := mem_image.mp hm
  simp only [box,mem_sigma] at v
  obtain ⟨l,r,t⟩ := v
  have hs := u _ l
  have z := (okA yp hs r t).1
  refine ⟨(qfacts yp hs r t).2.2,z.trans (by unfold K; linarith),?_⟩
  rw [famSum yp u]
  refine (sle fun w hw => row yp ly hs r t (u w hw)).trans ?_
  rw [← mul_sum]
  have sub : U ⊆ (P y).powerset := fun s h => mem_powerset.mpr (u _ h).1
  refine (ml ((ssub sub ?_).trans_eq
    (averageK (pl y) (val s*i*j))) b.le).trans (mr
    (by unfold K; linarith) (zp1 (z1 (pl y))))
  exact fun w hw _ => mnn
    (pnn fun p hp => (ep (pl _ _ (mpw hw hp))).le) (kpos (pl _) _ _)
end
end

end

#print axioms erdos_822
-- 'Erdos822.erdos_822' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos822

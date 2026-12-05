import KeyaiFormal.OrbitSeven.IntervalParameterBounds
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.NormNum.Prime

/-! Pratt certificate for the coordinate characteristic. The small factor
basis is independently published in Bernstein and Lange, SafeCurves,
"Proofs of primality" (https://safecurves.cr.yp.to/primeproofs.html).
Every factorization, primality leaf and modular power below is kernel
checked. Internal nodes apply Mathlib's Lucas primality theorem. -/
namespace OrbitSeven.CoordinatePrimeCertificate
open Nat

private theorem finite_lucas (p g : ℕ) (fs : List ℕ) (prod : p-1=fs.prod)
    (primes : ∀ q∈fs,Nat.Prime q) (fermat : (g:ZMod p)^(p-1)=1)
    (test : ∀ q∈fs, (g:ZMod p)^((p-1)/q)≠1) : Nat.Prime p := by
  apply lucas_primality p (g:ZMod p) fermat
  intro q hq hd
  rw [prod] at hd
  have mem_of_dvd (xs : List ℕ) (h : ∀ j∈xs,Nat.Prime j) (div : q∣xs.prod) : q∈xs := by
    induction xs with
    | nil => simp_all [hq.not_dvd_one]
    | cons x xs ih =>
      rw [List.prod_cons,hq.dvd_mul] at div
      rcases div with dx|dx
      · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (h x (by simp))).mp dx))
      · exact List.mem_cons.mpr (Or.inr (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) dx))
  exact test q (mem_of_dvd fs primes hd)

private theorem prime96557 : Nat.Prime 96557 := by
  apply finite_lucas 96557 2 [2,2,101,239] (by decide)
  · intro q h
    simp at h
    rcases h with rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
  · change (2:ZMod 96557)^96556=1
    reduce_mod_char
  · intro q h
    simp at h
    rcases h with rfl|rfl|rfl
    · change (2:ZMod 96557)^48278≠1
      reduce_mod_char; decide
    · change (2:ZMod 96557)^956≠1
      reduce_mod_char; decide
    · change (2:ZMod 96557)^404≠1
      reduce_mod_char; decide

private theorem prime1206781 : Nat.Prime 1206781 := by
  apply finite_lucas 1206781 10 [2,2,3,5,20113] (by decide)
  · intro q h
    simp at h
    rcases h with rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · change (10:ZMod 1206781)^1206780=1
    reduce_mod_char
  · intro q h
    simp at h
    rcases h with rfl|rfl|rfl|rfl
    · change (10:ZMod 1206781)^603390≠1
      reduce_mod_char; decide
    · change (10:ZMod 1206781)^402260≠1
      reduce_mod_char; decide
    · change (10:ZMod 1206781)^241356≠1
      reduce_mod_char; decide
    · change (10:ZMod 1206781)^60≠1
      reduce_mod_char; decide

private theorem prime7240687 : Nat.Prime 7240687 := by
  apply finite_lucas 7240687 3 [2,3,1206781] (by decide)
  · intro q h
    simp at h
    rcases h with rfl|rfl|rfl
    · norm_num
    · norm_num
    · exact prime1206781
  · change (3:ZMod 7240687)^7240686=1
    reduce_mod_char
  · intro q h
    simp at h
    rcases h with rfl|rfl|rfl
    · change (3:ZMod 7240687)^3620343≠1
      reduce_mod_char; decide
    · change (3:ZMod 7240687)^2413562≠1
      reduce_mod_char; decide
    · change (3:ZMod 7240687)^6≠1
      reduce_mod_char; decide

private theorem prime13331831 : Nat.Prime 13331831 := by
  apply finite_lucas 13331831 13 [2,5,971,1373] (by decide)
  · intro q h
    simp at h
    rcases h with rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · change (13:ZMod 13331831)^13331830=1
    reduce_mod_char
  · intro q h
    simp at h
    rcases h with rfl|rfl|rfl|rfl
    · change (13:ZMod 13331831)^6665915≠1
      reduce_mod_char; decide
    · change (13:ZMod 13331831)^2666366≠1
      reduce_mod_char; decide
    · change (13:ZMod 13331831)^13730≠1
      reduce_mod_char; decide
    · change (13:ZMod 13331831)^9710≠1
      reduce_mod_char; decide

private theorem prime107590001 : Nat.Prime 107590001 := by
  apply finite_lucas 107590001 3 [2,2,2,2,5,5,5,5,7,29,53] (by decide)
  · intro q h
    simp at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · change (3:ZMod 107590001)^107590000=1
    reduce_mod_char
  · intro q h
    simp at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    · change (3:ZMod 107590001)^53795000≠1
      reduce_mod_char; decide
    · change (3:ZMod 107590001)^21518000≠1
      reduce_mod_char; decide
    · change (3:ZMod 107590001)^15370000≠1
      reduce_mod_char; decide
    · change (3:ZMod 107590001)^3710000≠1
      reduce_mod_char; decide
    · change (3:ZMod 107590001)^2030000≠1
      reduce_mod_char; decide

private theorem prime173378833005251801 : Nat.Prime 173378833005251801 := by
  apply finite_lucas 173378833005251801 6 [2,2,2,5,5,2621,24809,13331831] (by decide)
  · intro q h
    simp at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime13331831
  · change (6:ZMod 173378833005251801)^173378833005251800=1
    reduce_mod_char
  · intro q h
    simp at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    · change (6:ZMod 173378833005251801)^86689416502625900≠1
      reduce_mod_char; decide
    · change (6:ZMod 173378833005251801)^34675766601050360≠1
      reduce_mod_char; decide
    · change (6:ZMod 173378833005251801)^66149879055800≠1
      reduce_mod_char; decide
    · change (6:ZMod 173378833005251801)^6988545810200≠1
      reduce_mod_char; decide
    · change (6:ZMod 173378833005251801)^13004877800≠1
      reduce_mod_char; decide

private theorem prime22149492674086928081353 : Nat.Prime 22149492674086928081353 := by
  apply finite_lucas 22149492674086928081353 5 [2,2,2,3,5323,173378833005251801] (by decide)
  · intro q h
    simp at h
    rcases h with rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime173378833005251801
  · change (5:ZMod 22149492674086928081353)^22149492674086928081352=1
    reduce_mod_char
  · intro q h
    simp at h
    rcases h with rfl|rfl|rfl|rfl
    · change (5:ZMod 22149492674086928081353)^11074746337043464040676≠1
      reduce_mod_char; decide
    · change (5:ZMod 22149492674086928081353)^7383164224695642693784≠1
      reduce_mod_char; decide
    · change (5:ZMod 22149492674086928081353)^4161091992126043224≠1
      reduce_mod_char; decide
    · change (5:ZMod 22149492674086928081353)^127752≠1
      reduce_mod_char; decide

private theorem prime132896956044521568488119 : Nat.Prime 132896956044521568488119 := by
  apply finite_lucas 132896956044521568488119 6 [2,3,22149492674086928081353] (by decide)
  · intro q h
    simp at h
    rcases h with rfl|rfl|rfl
    · norm_num
    · norm_num
    · exact prime22149492674086928081353
  · change (6:ZMod 132896956044521568488119)^132896956044521568488118=1
    reduce_mod_char
  · intro q h
    simp at h
    rcases h with rfl|rfl|rfl
    · change (6:ZMod 132896956044521568488119)^66448478022260784244059≠1
      reduce_mod_char; decide
    · change (6:ZMod 132896956044521568488119)^44298985348173856162706≠1
      reduce_mod_char; decide
    · change (6:ZMod 132896956044521568488119)^6≠1
      reduce_mod_char; decide

private theorem prime255515944373312847190720520512484175977 : Nat.Prime 255515944373312847190720520512484175977 := by
  apply finite_lucas 255515944373312847190720520512484175977 3 [2,2,2,7,7,11,1627,2657,4423,41201,96557,7240687,107590001] (by decide)
  · intro q h
    simp at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime96557
    · exact prime7240687
    · exact prime107590001
  · change (3:ZMod 255515944373312847190720520512484175977)^255515944373312847190720520512484175976=1
    reduce_mod_char
  · intro q h
    simp at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change (3:ZMod 255515944373312847190720520512484175977)^127757972186656423595360260256242087988≠1
      reduce_mod_char; decide
    · change (3:ZMod 255515944373312847190720520512484175977)^36502277767616121027245788644640596568≠1
      reduce_mod_char; decide
    · change (3:ZMod 255515944373312847190720520512484175977)^23228722215755713380974592773862197816≠1
      reduce_mod_char; decide
    · change (3:ZMod 255515944373312847190720520512484175977)^157047292177819820031174259688066488≠1
      reduce_mod_char; decide
    · change (3:ZMod 255515944373312847190720520512484175977)^96167084822473785167753300907972968≠1
      reduce_mod_char; decide
    · change (3:ZMod 255515944373312847190720520512484175977)^57769826898782013834664372713652312≠1
      reduce_mod_char; decide
    · change (3:ZMod 255515944373312847190720520512484175977)^6201692783507993669831327407404776≠1
      reduce_mod_char; decide
    · change (3:ZMod 255515944373312847190720520512484175977)^2646270538369179315748423423599368≠1
      reduce_mod_char; decide
    · change (3:ZMod 255515944373312847190720520512484175977)^35288908963101546467996824129048≠1
      reduce_mod_char; decide
    · change (3:ZMod 255515944373312847190720520512484175977)^2374904191824599455024826335976≠1
      reduce_mod_char; decide

private theorem prime205115282021455665897114700593932402728804164701536103180137503955397371 : Nat.Prime 205115282021455665897114700593932402728804164701536103180137503955397371 := by
  apply finite_lucas 205115282021455665897114700593932402728804164701536103180137503955397371 10 [2,3,5,29,29,31,7723,132896956044521568488119,255515944373312847190720520512484175977] (by decide)
  · intro q h
    simp at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime132896956044521568488119
    · exact prime255515944373312847190720520512484175977
  · change (10:ZMod 205115282021455665897114700593932402728804164701536103180137503955397371)^205115282021455665897114700593932402728804164701536103180137503955397370=1
    reduce_mod_char
  · intro q h
    simp at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change (10:ZMod 205115282021455665897114700593932402728804164701536103180137503955397371)^102557641010727832948557350296966201364402082350768051590068751977698685≠1
      reduce_mod_char; decide
    · change (10:ZMod 205115282021455665897114700593932402728804164701536103180137503955397371)^68371760673818555299038233531310800909601388233845367726712501318465790≠1
      reduce_mod_char; decide
    · change (10:ZMod 205115282021455665897114700593932402728804164701536103180137503955397371)^41023056404291133179422940118786480545760832940307220636027500791079474≠1
      reduce_mod_char; decide
    · change (10:ZMod 205115282021455665897114700593932402728804164701536103180137503955397371)^7072940759360540203348782779101117335476005679363313902763362205358530≠1
      reduce_mod_char; decide
    · change (10:ZMod 205115282021455665897114700593932402728804164701536103180137503955397371)^6616622000692118254745635503030077507380779506501164618714113030819270≠1
      reduce_mod_char; decide
    · change (10:ZMod 205115282021455665897114700593932402728804164701536103180137503955397371)^26559016188198325248881872406310035313842310591937861346644762910190≠1
      reduce_mod_char; decide
    · change (10:ZMod 205115282021455665897114700593932402728804164701536103180137503955397371)^1543415952677955745309227852991199086604869270230≠1
      reduce_mod_char; decide
    · change (10:ZMod 205115282021455665897114700593932402728804164701536103180137503955397371)^802749442992798076634733441528810≠1
      reduce_mod_char; decide

private theorem prime115792089237316195423570985008687907853269984665640564039457584007908834671663 : Nat.Prime 115792089237316195423570985008687907853269984665640564039457584007908834671663 := by
  apply finite_lucas 115792089237316195423570985008687907853269984665640564039457584007908834671663 3 [2,3,7,13441,205115282021455665897114700593932402728804164701536103180137503955397371] (by decide)
  · intro q h
    simp at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime205115282021455665897114700593932402728804164701536103180137503955397371
  · change (3:ZMod 115792089237316195423570985008687907853269984665640564039457584007908834671663)^115792089237316195423570985008687907853269984665640564039457584007908834671662=1
    reduce_mod_char
  · intro q h
    simp at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    · change (3:ZMod 115792089237316195423570985008687907853269984665640564039457584007908834671663)^57896044618658097711785492504343953926634992332820282019728792003954417335831≠1
      reduce_mod_char; decide
    · change (3:ZMod 115792089237316195423570985008687907853269984665640564039457584007908834671663)^38597363079105398474523661669562635951089994888546854679819194669302944890554≠1
      reduce_mod_char; decide
    · change (3:ZMod 115792089237316195423570985008687907853269984665640564039457584007908834671663)^16541727033902313631938712144098272550467140666520080577065369143986976381666≠1
      reduce_mod_char; decide
    · change (3:ZMod 115792089237316195423570985008687907853269984665640564039457584007908834671663)^8614841844901137967678817424945160914609774917464516333565775166126689582≠1
      reduce_mod_char; decide
    · change (3:ZMod 115792089237316195423570985008687907853269984665640564039457584007908834671663)^564522≠1
      reduce_mod_char; decide

theorem coordinate_prime : IntervalParameters.p.Prime := prime115792089237316195423570985008687907853269984665640564039457584007908834671663

end OrbitSeven.CoordinatePrimeCertificate

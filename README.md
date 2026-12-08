# Byways

A road-drawing traffic game for phone browsers. Connect houses to buildings of the same colour, and keep the traffic moving as the town grows.

I built it for myself, to learn how a game like this works. It's inspired by [Mini Motorways](https://dinopoloclub.com/games/mini-motorways/) by Dinosaur Polo Club. If you like the idea, please buy the original.

## What's in it

- **Four maps.** Reach a map's trip target to unlock the next one.
- **Weekly upgrades.** Choose from extras such as roundabouts, express tunnels and a bulldozer.
- **Traffic you can read.** Roads turn red where cars are stuck, and buildings pulse when they're filling up.
- **Colour shapes.** An option that adds a shape to each colour, for anyone who finds the colours hard to tell apart.
- **Offline play.** Once it's loaded, it works without a signal.

## How it's built

Plain HTML, CSS and JavaScript, drawn on a canvas. There are no libraries, no build step and no tracking. Progress is saved in the browser.

| File | What it does |
| --- | --- |
| `index.html` | The page, its styles and the menus |
| `game.js` | The game: maps, traffic, drawing and sound |
| `sw.js` | Saves the files for offline play. To release an update, change `VERSION`. |
